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
def q11EdgeS002G023082F04U : Rat := ((34669634425703073280709 : Rat) / 5031641552646805205000)
def q11EdgeS002G023082F04LogArgument : Rat := ((1202813208543071223735529681652696916311542681 : Rat) / 25317416714321952595474113293215092025000000)
def q11EdgeS002G023082F04AtanArgument : Rat := ((34669634425703073280709 : Rat) / 910855274550000000000)
theorem q11EdgeS002G023082F04U_exact : q11EdgeS002G023082X + frequencyEdge 4 = q11EdgeS002G023082F04U := by
  have hBridge1 : q11EdgeS002G023082X = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027247438792449858209 : Int) * 2 + (9 : Int) * 5031641552646805205000) * (5031641552646805205000 : Int) = (34669634425703073280709 : Int) * 5031641552646805205000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G023082X + frequencyEdge 4) = N3.frac (34669634425703073280709) (5031641552646805205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G023082F04U = N3.frac (34669634425703073280709) (5031641552646805205000) := rfl
  have hInt9 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34669634425703073280709 : Int) * 5031641552646805205000 = (34669634425703073280709 : Int) * 5031641552646805205000 := rfl
  have hBridge12 : (q11EdgeS002G023082X + frequencyEdge 4) = q11EdgeS002G023082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G023082F04LogArgument_exact : q11EdgeS002G023082F04U ^ 2 + q11EdgeS002G023082Y ^ 2 = q11EdgeS002G023082F04LogArgument := by
  have hBridge1 : q11EdgeS002G023082F04U = N3.frac (34669634425703073280709) (5031641552646805205000) := rfl
  have hInt2 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34669634425703073280709 : Int) * (34669634425703073280709 : Int) * (25317416714321952595474113293215092025000000 : Int) = (1201983551211895667857827181652696916311542681 : Int) * 5031641552646805205000 * 5031641552646805205000 := rfl
  have hBridge6 : (q11EdgeS002G023082F04U * q11EdgeS002G023082F04U) = N3.frac (1201983551211895667857827181652696916311542681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F04U ^ 2) = (q11EdgeS002G023082F04U * q11EdgeS002G023082F04U) := pow_two q11EdgeS002G023082F04U
  have hBridge8 : (q11EdgeS002G023082F04U ^ 2) = N3.frac (1201983551211895667857827181652696916311542681) (25317416714321952595474113293215092025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1201983551211895667857827181652696916311542681 : Int) * 1012696668572878103818964531728603681 + (33186293247022235108100000000000000 : Int) * 25317416714321952595474113293215092025000000) * (25317416714321952595474113293215092025000000 : Int) = (1202813208543071223735529681652696916311542681 : Int) * 25317416714321952595474113293215092025000000 * 1012696668572878103818964531728603681 := rfl
  have hBridge21 : ((q11EdgeS002G023082F04U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = N3.frac (1202813208543071223735529681652696916311542681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G023082F04LogArgument = N3.frac (1202813208543071223735529681652696916311542681) (25317416714321952595474113293215092025000000) := rfl
  have hInt23 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1202813208543071223735529681652696916311542681 : Int) * 25317416714321952595474113293215092025000000 = (1202813208543071223735529681652696916311542681 : Int) * 25317416714321952595474113293215092025000000 := rfl
  have hBridge26 : ((q11EdgeS002G023082F04U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = q11EdgeS002G023082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G023082F04AtanArgument_exact : q11EdgeS002G023082F04U / q11EdgeS002G023082Y = q11EdgeS002G023082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G023082F04U = N3.frac (34669634425703073280709) (5031641552646805205000) := rfl
  have hBridge2 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (182171054910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34669634425703073280709 : Int) * 1006328310529361041 * (910855274550000000000 : Int) = (34669634425703073280709 : Int) * 5031641552646805205000 * (182171054910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G023082F04U / q11EdgeS002G023082Y) = N3.frac (34669634425703073280709) (910855274550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G023082F04AtanArgument = N3.frac (34669634425703073280709) (910855274550000000000) := rfl
  have hInt10 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34669634425703073280709 : Int) * 910855274550000000000 = (34669634425703073280709 : Int) * 910855274550000000000 := rfl
  have hBridge13 : (q11EdgeS002G023082F04U / q11EdgeS002G023082Y) = q11EdgeS002G023082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G023082F04LogK : Int := 6
def q11EdgeS002G023082F04LogDown : Rat := ((816203872959 : Rat) / 1099511627776)
def q11EdgeS002G023082F04LogUp : Rat := ((12753185515 : Rat) / 17179869184)
def q11EdgeS002G023082F04LogY : Rat := ((-283307754817 : Rat) / 1915715500735)
theorem q11EdgeS002G023082F04LogK_exact : logRed q11EdgeS002G023082F04LogArgument = q11EdgeS002G023082F04LogK := by
  have hBridge1 : q11EdgeS002G023082F04LogArgument = N3.frac (1202813208543071223735529681652696916311542681) (25317416714321952595474113293215092025000000) := rfl
  have hInt2 : (25317416714321952595474113293215092025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (672174019189750385917263612101470000167721 : Int) * 1202813208543071223735529681652696916311542681 + (-31934529412850829016823255883587203212087930 : Int) * 25317416714321952595474113293215092025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G023082F04LogArgument.num = (1202813208543071223735529681652696916311542681 : Int) ∧ q11EdgeS002G023082F04LogArgument.den = (25317416714321952595474113293215092025000000 : Nat) := N3.canonical hInt2 (672174019189750385917263612101470000167721) (-31934529412850829016823255883587203212087930) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1202813208543071223735529681652696916311542681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1202813208543071223735529681652696916311542681 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1202813208543071223735529681652696916311542681 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25317416714321952595474113293215092025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25317416714321952595474113293215092025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25317416714321952595474113293215092025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (810157334858302483055171625382882944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1202813208543071223735529681652696916311542681 : Int) * 1 * (810157334858302483055171625382882944800000000 : Int) = (1202813208543071223735529681652696916311542681 : Int) * 25317416714321952595474113293215092025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G023082F04LogArgument / pow2z (5 : Int)) = N3.frac (1202813208543071223735529681652696916311542681) (810157334858302483055171625382882944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (810157334858302483055171625382882944800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810157334858302483055171625382882944799999999 rfl
  have hInt41 : (4 : Int) * 810157334858302483055171625382882944800000000 < (1202813208543071223735529681652696916311542681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367810286196003738985902543426558969734628042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G023082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G023082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G023082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1202813208543071223735529681652696916311542681 : Int) - (Nat.log2 25317416714321952595474113293215092025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G023082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G023082F04LogDown_exact : rdn (q11EdgeS002G023082F04LogArgument / pow2z q11EdgeS002G023082F04LogK) = q11EdgeS002G023082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G023082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G023082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F04LogArgument = N3.frac (1202813208543071223735529681652696916311542681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1620314669716604966110343250765765889600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1202813208543071223735529681652696916311542681 : Int) * 1 * (1620314669716604966110343250765765889600000000 : Int) = (1202813208543071223735529681652696916311542681 : Int) * 25317416714321952595474113293215092025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F04LogArgument / pow2z q11EdgeS002G023082F04LogK) = N3.frac (1202813208543071223735529681652696916311542681) (1620314669716604966110343250765765889600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1620314669716604966110343250765765889600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816203872959 : Int) * 1620314669716604966110343250765765889600000000 ≤ (1202813208543071223735529681652696916311542681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 689706323841424575615606732665919797609107456 rfl
  have hInt18 : (1202813208543071223735529681652696916311542681 : Int) * 1099511627776 < ((816203872959 : Int)+1) * 1620314669716604966110343250765765889600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 930608345875180390494736518099846091990892543 rfl
  have hBridge19 : (rdn (q11EdgeS002G023082F04LogArgument / pow2z q11EdgeS002G023082F04LogK)) = N3.frac (816203872959) 1099511627776 := root129_rdn_cert (816203872959 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082F04LogDown = N3.frac (816203872959) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816203872959 : Int) * 1099511627776 = (816203872959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G023082F04LogArgument / pow2z q11EdgeS002G023082F04LogK)) = q11EdgeS002G023082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082F04LogUp_exact : rup (q11EdgeS002G023082F04LogArgument / pow2z q11EdgeS002G023082F04LogK) = q11EdgeS002G023082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G023082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G023082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F04LogArgument = N3.frac (1202813208543071223735529681652696916311542681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1620314669716604966110343250765765889600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1202813208543071223735529681652696916311542681 : Int) * 1 * (1620314669716604966110343250765765889600000000 : Int) = (1202813208543071223735529681652696916311542681 : Int) * 25317416714321952595474113293215092025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F04LogArgument / pow2z q11EdgeS002G023082F04LogK) = N3.frac (1202813208543071223735529681652696916311542681) (1620314669716604966110343250765765889600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1620314669716604966110343250765765889600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816203872960 : Int)-1) * 1620314669716604966110343250765765889600000000 < (1202813208543071223735529681652696916311542681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 689706323841424575615606732665919797609107455 rfl
  have hInt18 : (1202813208543071223735529681652696916311542681 : Int) * 1099511627776 ≤ (816203872960 : Int) * 1620314669716604966110343250765765889600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 930608345875180390494736518099846091990892544 rfl
  have hBridge19 : (rup (q11EdgeS002G023082F04LogArgument / pow2z q11EdgeS002G023082F04LogK)) = N3.frac (816203872960) 1099511627776 := root129_rup_cert (816203872960 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082F04LogUp = N3.frac (12753185515) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816203872960 : Int) * 17179869184 = (12753185515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G023082F04LogArgument / pow2z q11EdgeS002G023082F04LogK)) = q11EdgeS002G023082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082F04LogY_exact : logCoordinate q11EdgeS002G023082F04LogDown = q11EdgeS002G023082F04LogY := by
  have hBridge1 : q11EdgeS002G023082F04LogDown = N3.frac (816203872959) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((816203872959 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-283307754817 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G023082F04LogDown - (1 : Rat)) = N3.frac (-283307754817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((816203872959 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1915715500735 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G023082F04LogDown + (1 : Rat)) = N3.frac (1915715500735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-283307754817 : Int) * 1099511627776 * (1915715500735 : Int) = (-283307754817 : Int) * 1099511627776 * (1915715500735 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G023082F04LogDown - (1 : Rat)) / (q11EdgeS002G023082F04LogDown + (1 : Rat))) = N3.frac (-283307754817) (1915715500735) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G023082F04LogDown = ((q11EdgeS002G023082F04LogDown - (1 : Rat)) / (q11EdgeS002G023082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G023082F04LogDown = N3.frac (-283307754817) (1915715500735) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G023082F04LogY = N3.frac (-283307754817) (1915715500735) := rfl
  have hInt23 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-283307754817 : Int) * 1915715500735 = (-283307754817 : Int) * 1915715500735 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G023082F04LogDown = q11EdgeS002G023082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G023082F04LogH0 : Rat := ((464771867477482187119115908352973686178434316499355608085875422637987107198389284046549187550598821440977903078628802006751612 : Rat) / 461363642761312117531904185287412410451974067277848831508952276766145974976964137369199614175369892886839822494693407783203125)
def q11EdgeS002G023082F04LogH1 : Rat := ((42463060927599647789454951986519355111717596533438639682872018646179279706606538704301257455005290183 : Rat) / 125713333005685041042541366915006074189242447133202276399993500114613277419163763241379702987333203125)
def q11EdgeS002G023082F04LogH2 : Rat := ((6959802352377222393908491542387005578713054266773121497404505405751148181472 : Rat) / 34254632638173497439111851227727346138754721528118948357997536683416931203125)
def q11EdgeS002G023082F04LogH3 : Rat := ((1356483555104209507230139708615131017972221028285423 : Rat) / 9333774144093038500807788086406617502396799484083125)
def q11EdgeS002G023082F04LogH4 : Rat := ((41091994232774914121273876 : Rat) / 363326622095878826768482275)
def q11EdgeS002G023082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082F04LogP1 : Rat := ((80263283939449386703489 : Rat) / 3669965879756351785540225)
def q11EdgeS002G023082F04LogP2 : Rat := ((6442194748744673860882299566335614710404773121 : Rat) / 13468649558575813132478770687455436511395093050625)
def q11EdgeS002G023082F04LogP3 : Rat := ((517071706311723558571319910759340332060468898805823420000697144119169 : Rat) / 49429484326368683173321574643185203663426726591802234282824728258898890625)
def q11EdgeS002G023082F04LogP4 : Rat := ((41501873180753451575652204983901299833699729756971359923657965371813610699404261099484080641 : Rat) / 181404520931724445948833141291495056550133401346612231457422078087465046780900091257402168812890625)
def q11EdgeS002G023082F04LogP5 : Rat := ((3331076631125833743748177200379141889796304391798168231709680156709583522711888819483930751490613114576892832056449 : Rat) / 665748402252975638574176313546049654331852910934846798714216849590398232289991540215295258550317305753015616875459462890625)
def q11EdgeS002G023082F04LogP6 : Rat := ((267363149468117300558898194824566836868920837846579230518128593743531975729974464273643857032801287343102610328207788285882891920873250561 : Rat) / 2443273920770727312550053357648214600641653460715658349427999543922447869426347005212142536905746049656154602860102118713313208063385566855712890625)
theorem q11EdgeS002G023082F04LogH6_exact : hsum (q11EdgeS002G023082F04LogY ^ 2) 6 0 = q11EdgeS002G023082F04LogH6 := by
  have hBridge1 : q11EdgeS002G023082F04LogY = N3.frac (-283307754817) (1915715500735) := rfl
  have hInt2 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283307754817 : Int) * (-283307754817 : Int) * (3669965879756351785540225 : Int) = (80263283939449386703489 : Int) * 1915715500735 * 1915715500735 := rfl
  have hBridge6 : (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) = N3.frac (80263283939449386703489) (3669965879756351785540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F04LogY ^ 2) = (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) := pow_two q11EdgeS002G023082F04LogY
  have hBridge8 : (q11EdgeS002G023082F04LogY ^ 2) = N3.frac (80263283939449386703489) (3669965879756351785540225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G023082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G023082F04LogH5_exact : hsum (q11EdgeS002G023082F04LogY ^ 2) 5 1 = q11EdgeS002G023082F04LogH5 := by
  have hBridge1 : q11EdgeS002G023082F04LogY = N3.frac (-283307754817) (1915715500735) := rfl
  have hInt2 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283307754817 : Int) * (-283307754817 : Int) * (3669965879756351785540225 : Int) = (80263283939449386703489 : Int) * 1915715500735 * 1915715500735 := rfl
  have hBridge6 : (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) = N3.frac (80263283939449386703489) (3669965879756351785540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F04LogY ^ 2) = (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) := pow_two q11EdgeS002G023082F04LogY
  have hBridge8 : (q11EdgeS002G023082F04LogY ^ 2) = N3.frac (80263283939449386703489) (3669965879756351785540225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80263283939449386703489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3669965879756351785540225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G023082F04LogY ^ 2) * q11EdgeS002G023082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082F04LogY ^ 2) * q11EdgeS002G023082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082F04LogY ^ 2) * q11EdgeS002G023082F04LogH6)) = q11EdgeS002G023082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F04LogY ^ 2) 5 0 q11EdgeS002G023082F04LogH6 q11EdgeS002G023082F04LogH5 q11EdgeS002G023082F04LogH6_exact hBridge32
theorem q11EdgeS002G023082F04LogH4_exact : hsum (q11EdgeS002G023082F04LogY ^ 2) 4 2 = q11EdgeS002G023082F04LogH4 := by
  have hBridge1 : q11EdgeS002G023082F04LogY = N3.frac (-283307754817) (1915715500735) := rfl
  have hInt2 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283307754817 : Int) * (-283307754817 : Int) * (3669965879756351785540225 : Int) = (80263283939449386703489 : Int) * 1915715500735 * 1915715500735 := rfl
  have hBridge6 : (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) = N3.frac (80263283939449386703489) (3669965879756351785540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F04LogY ^ 2) = (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) := pow_two q11EdgeS002G023082F04LogY
  have hBridge8 : (q11EdgeS002G023082F04LogY ^ 2) = N3.frac (80263283939449386703489) (3669965879756351785540225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F04LogH4 = N3.frac (41091994232774914121273876) (363326622095878826768482275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40369624677319869640942475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80263283939449386703489 : Int) * (1 : Int) * (40369624677319869640942475 : Int) = (80263283939449386703489 : Int) * 3669965879756351785540225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G023082F04LogY ^ 2) * q11EdgeS002G023082F04LogH5) = N3.frac (80263283939449386703489) (40369624677319869640942475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40369624677319869640942475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363326622095878826768482275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40369624677319869640942475 + (80263283939449386703489 : Int) * 9) * (363326622095878826768482275 : Int) = (41091994232774914121273876 : Int) * 9 * 40369624677319869640942475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082F04LogY ^ 2) * q11EdgeS002G023082F04LogH5)) = N3.frac (41091994232774914121273876) (363326622095878826768482275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363326622095878826768482275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363326622095878826768482275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41091994232774914121273876 : Int) * 363326622095878826768482275 = (41091994232774914121273876 : Int) * 363326622095878826768482275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082F04LogY ^ 2) * q11EdgeS002G023082F04LogH5)) = q11EdgeS002G023082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F04LogY ^ 2) 4 1 q11EdgeS002G023082F04LogH5 q11EdgeS002G023082F04LogH4 q11EdgeS002G023082F04LogH5_exact hBridge32
theorem q11EdgeS002G023082F04LogH3_exact : hsum (q11EdgeS002G023082F04LogY ^ 2) 3 3 = q11EdgeS002G023082F04LogH3 := by
  have hBridge1 : q11EdgeS002G023082F04LogY = N3.frac (-283307754817) (1915715500735) := rfl
  have hInt2 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283307754817 : Int) * (-283307754817 : Int) * (3669965879756351785540225 : Int) = (80263283939449386703489 : Int) * 1915715500735 * 1915715500735 := rfl
  have hBridge6 : (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) = N3.frac (80263283939449386703489) (3669965879756351785540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F04LogY ^ 2) = (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) := pow_two q11EdgeS002G023082F04LogY
  have hBridge8 : (q11EdgeS002G023082F04LogY ^ 2) = N3.frac (80263283939449386703489) (3669965879756351785540225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F04LogH3 = N3.frac (1356483555104209507230139708615131017972221028285423) (9333774144093038500807788086406617502396799484083125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F04LogH4 = N3.frac (41091994232774914121273876) (363326622095878826768482275) := rfl
  have hInt19 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363326622095878826768482275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1333396306299005500115398298058088214628114212011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80263283939449386703489 : Int) * (41091994232774914121273876 : Int) * (1333396306299005500115398298058088214628114212011875 : Int) = (3298178400743429587820201508148971906300973753364 : Int) * 3669965879756351785540225 * 363326622095878826768482275 := rfl
  have hBridge23 : ((q11EdgeS002G023082F04LogY ^ 2) * q11EdgeS002G023082F04LogH4) = N3.frac (3298178400743429587820201508148971906300973753364) (1333396306299005500115398298058088214628114212011875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1333396306299005500115398298058088214628114212011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9333774144093038500807788086406617502396799484083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1333396306299005500115398298058088214628114212011875 + (3298178400743429587820201508148971906300973753364 : Int) * 7) * (9333774144093038500807788086406617502396799484083125 : Int) = (1356483555104209507230139708615131017972221028285423 : Int) * 7 * 1333396306299005500115398298058088214628114212011875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082F04LogY ^ 2) * q11EdgeS002G023082F04LogH4)) = N3.frac (1356483555104209507230139708615131017972221028285423) (9333774144093038500807788086406617502396799484083125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9333774144093038500807788086406617502396799484083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9333774144093038500807788086406617502396799484083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1356483555104209507230139708615131017972221028285423 : Int) * 9333774144093038500807788086406617502396799484083125 = (1356483555104209507230139708615131017972221028285423 : Int) * 9333774144093038500807788086406617502396799484083125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082F04LogY ^ 2) * q11EdgeS002G023082F04LogH4)) = q11EdgeS002G023082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F04LogY ^ 2) 3 2 q11EdgeS002G023082F04LogH4 q11EdgeS002G023082F04LogH3 q11EdgeS002G023082F04LogH4_exact hBridge32
theorem q11EdgeS002G023082F04LogH2_exact : hsum (q11EdgeS002G023082F04LogY ^ 2) 2 4 = q11EdgeS002G023082F04LogH2 := by
  have hBridge1 : q11EdgeS002G023082F04LogY = N3.frac (-283307754817) (1915715500735) := rfl
  have hInt2 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283307754817 : Int) * (-283307754817 : Int) * (3669965879756351785540225 : Int) = (80263283939449386703489 : Int) * 1915715500735 * 1915715500735 := rfl
  have hBridge6 : (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) = N3.frac (80263283939449386703489) (3669965879756351785540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F04LogY ^ 2) = (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) := pow_two q11EdgeS002G023082F04LogY
  have hBridge8 : (q11EdgeS002G023082F04LogY ^ 2) = N3.frac (80263283939449386703489) (3669965879756351785540225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F04LogH2 = N3.frac (6959802352377222393908491542387005578713054266773121497404505405751148181472) (34254632638173497439111851227727346138754721528118948357997536683416931203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F04LogH3 = N3.frac (1356483555104209507230139708615131017972221028285423) (9333774144093038500807788086406617502396799484083125) := rfl
  have hInt19 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9333774144093038500807788086406617502396799484083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34254632638173497439111851227727346138754721528118948357997536683416931203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80263283939449386703489 : Int) * (1356483555104209507230139708615131017972221028285423 : Int) * (34254632638173497439111851227727346138754721528118948357997536683416931203125 : Int) = (108875824742522906086121296841536350962109961149331825804998069067761940847 : Int) * 3669965879756351785540225 * 9333774144093038500807788086406617502396799484083125 := rfl
  have hBridge23 : ((q11EdgeS002G023082F04LogY ^ 2) * q11EdgeS002G023082F04LogH3) = N3.frac (108875824742522906086121296841536350962109961149331825804998069067761940847) (34254632638173497439111851227727346138754721528118948357997536683416931203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34254632638173497439111851227727346138754721528118948357997536683416931203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34254632638173497439111851227727346138754721528118948357997536683416931203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34254632638173497439111851227727346138754721528118948357997536683416931203125 + (108875824742522906086121296841536350962109961149331825804998069067761940847 : Int) * 5) * (34254632638173497439111851227727346138754721528118948357997536683416931203125 : Int) = (6959802352377222393908491542387005578713054266773121497404505405751148181472 : Int) * 5 * 34254632638173497439111851227727346138754721528118948357997536683416931203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082F04LogY ^ 2) * q11EdgeS002G023082F04LogH3)) = N3.frac (6959802352377222393908491542387005578713054266773121497404505405751148181472) (34254632638173497439111851227727346138754721528118948357997536683416931203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34254632638173497439111851227727346138754721528118948357997536683416931203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34254632638173497439111851227727346138754721528118948357997536683416931203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6959802352377222393908491542387005578713054266773121497404505405751148181472 : Int) * 34254632638173497439111851227727346138754721528118948357997536683416931203125 = (6959802352377222393908491542387005578713054266773121497404505405751148181472 : Int) * 34254632638173497439111851227727346138754721528118948357997536683416931203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082F04LogY ^ 2) * q11EdgeS002G023082F04LogH3)) = q11EdgeS002G023082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F04LogY ^ 2) 2 3 q11EdgeS002G023082F04LogH3 q11EdgeS002G023082F04LogH2 q11EdgeS002G023082F04LogH3_exact hBridge32
theorem q11EdgeS002G023082F04LogH1_exact : hsum (q11EdgeS002G023082F04LogY ^ 2) 1 5 = q11EdgeS002G023082F04LogH1 := by
  have hBridge1 : q11EdgeS002G023082F04LogY = N3.frac (-283307754817) (1915715500735) := rfl
  have hInt2 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283307754817 : Int) * (-283307754817 : Int) * (3669965879756351785540225 : Int) = (80263283939449386703489 : Int) * 1915715500735 * 1915715500735 := rfl
  have hBridge6 : (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) = N3.frac (80263283939449386703489) (3669965879756351785540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F04LogY ^ 2) = (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) := pow_two q11EdgeS002G023082F04LogY
  have hBridge8 : (q11EdgeS002G023082F04LogY ^ 2) = N3.frac (80263283939449386703489) (3669965879756351785540225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F04LogH1 = N3.frac (42463060927599647789454951986519355111717596533438639682872018646179279706606538704301257455005290183) (125713333005685041042541366915006074189242447133202276399993500114613277419163763241379702987333203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F04LogH2 = N3.frac (6959802352377222393908491542387005578713054266773121497404505405751148181472) (34254632638173497439111851227727346138754721528118948357997536683416931203125) := rfl
  have hInt19 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34254632638173497439111851227727346138754721528118948357997536683416931203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125713333005685041042541366915006074189242447133202276399993500114613277419163763241379702987333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80263283939449386703489 : Int) * (6959802352377222393908491542387005578713054266773121497404505405751148181472 : Int) * (125713333005685041042541366915006074189242447133202276399993500114613277419163763241379702987333203125 : Int) = (558616592371300775274496348183997048636780822371214216207518607974853900218617623841356459227555808 : Int) * 3669965879756351785540225 * 34254632638173497439111851227727346138754721528118948357997536683416931203125 := rfl
  have hBridge23 : ((q11EdgeS002G023082F04LogY ^ 2) * q11EdgeS002G023082F04LogH2) = N3.frac (558616592371300775274496348183997048636780822371214216207518607974853900218617623841356459227555808) (125713333005685041042541366915006074189242447133202276399993500114613277419163763241379702987333203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125713333005685041042541366915006074189242447133202276399993500114613277419163763241379702987333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125713333005685041042541366915006074189242447133202276399993500114613277419163763241379702987333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125713333005685041042541366915006074189242447133202276399993500114613277419163763241379702987333203125 + (558616592371300775274496348183997048636780822371214216207518607974853900218617623841356459227555808 : Int) * 3) * (125713333005685041042541366915006074189242447133202276399993500114613277419163763241379702987333203125 : Int) = (42463060927599647789454951986519355111717596533438639682872018646179279706606538704301257455005290183 : Int) * 3 * 125713333005685041042541366915006074189242447133202276399993500114613277419163763241379702987333203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082F04LogY ^ 2) * q11EdgeS002G023082F04LogH2)) = N3.frac (42463060927599647789454951986519355111717596533438639682872018646179279706606538704301257455005290183) (125713333005685041042541366915006074189242447133202276399993500114613277419163763241379702987333203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125713333005685041042541366915006074189242447133202276399993500114613277419163763241379702987333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125713333005685041042541366915006074189242447133202276399993500114613277419163763241379702987333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42463060927599647789454951986519355111717596533438639682872018646179279706606538704301257455005290183 : Int) * 125713333005685041042541366915006074189242447133202276399993500114613277419163763241379702987333203125 = (42463060927599647789454951986519355111717596533438639682872018646179279706606538704301257455005290183 : Int) * 125713333005685041042541366915006074189242447133202276399993500114613277419163763241379702987333203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082F04LogY ^ 2) * q11EdgeS002G023082F04LogH2)) = q11EdgeS002G023082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F04LogY ^ 2) 1 4 q11EdgeS002G023082F04LogH2 q11EdgeS002G023082F04LogH1 q11EdgeS002G023082F04LogH2_exact hBridge32
theorem q11EdgeS002G023082F04LogH0_exact : hsum (q11EdgeS002G023082F04LogY ^ 2) 0 6 = q11EdgeS002G023082F04LogH0 := by
  have hBridge1 : q11EdgeS002G023082F04LogY = N3.frac (-283307754817) (1915715500735) := rfl
  have hInt2 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283307754817 : Int) * (-283307754817 : Int) * (3669965879756351785540225 : Int) = (80263283939449386703489 : Int) * 1915715500735 * 1915715500735 := rfl
  have hBridge6 : (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) = N3.frac (80263283939449386703489) (3669965879756351785540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F04LogY ^ 2) = (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) := pow_two q11EdgeS002G023082F04LogY
  have hBridge8 : (q11EdgeS002G023082F04LogY ^ 2) = N3.frac (80263283939449386703489) (3669965879756351785540225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F04LogH0 = N3.frac (464771867477482187119115908352973686178434316499355608085875422637987107198389284046549187550598821440977903078628802006751612) (461363642761312117531904185287412410451974067277848831508952276766145974976964137369199614175369892886839822494693407783203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F04LogH1 = N3.frac (42463060927599647789454951986519355111717596533438639682872018646179279706606538704301257455005290183) (125713333005685041042541366915006074189242447133202276399993500114613277419163763241379702987333203125) := rfl
  have hInt19 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125713333005685041042541366915006074189242447133202276399993500114613277419163763241379702987333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (461363642761312117531904185287412410451974067277848831508952276766145974976964137369199614175369892886839822494693407783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80263283939449386703489 : Int) * (42463060927599647789454951986519355111717596533438639682872018646179279706606538704301257455005290183 : Int) * (461363642761312117531904185287412410451974067277848831508952276766145974976964137369199614175369892886839822494693407783203125 : Int) = (3408224716170069587211723065561275726460249221506776576923145871841132221425146677349573375228928554138080583935394223548487 : Int) * 3669965879756351785540225 * 125713333005685041042541366915006074189242447133202276399993500114613277419163763241379702987333203125 := rfl
  have hBridge23 : ((q11EdgeS002G023082F04LogY ^ 2) * q11EdgeS002G023082F04LogH1) = N3.frac (3408224716170069587211723065561275726460249221506776576923145871841132221425146677349573375228928554138080583935394223548487) (461363642761312117531904185287412410451974067277848831508952276766145974976964137369199614175369892886839822494693407783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (461363642761312117531904185287412410451974067277848831508952276766145974976964137369199614175369892886839822494693407783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (461363642761312117531904185287412410451974067277848831508952276766145974976964137369199614175369892886839822494693407783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 461363642761312117531904185287412410451974067277848831508952276766145974976964137369199614175369892886839822494693407783203125 + (3408224716170069587211723065561275726460249221506776576923145871841132221425146677349573375228928554138080583935394223548487 : Int) * 1) * (461363642761312117531904185287412410451974067277848831508952276766145974976964137369199614175369892886839822494693407783203125 : Int) = (464771867477482187119115908352973686178434316499355608085875422637987107198389284046549187550598821440977903078628802006751612 : Int) * 1 * 461363642761312117531904185287412410451974067277848831508952276766145974976964137369199614175369892886839822494693407783203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082F04LogY ^ 2) * q11EdgeS002G023082F04LogH1)) = N3.frac (464771867477482187119115908352973686178434316499355608085875422637987107198389284046549187550598821440977903078628802006751612) (461363642761312117531904185287412410451974067277848831508952276766145974976964137369199614175369892886839822494693407783203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (461363642761312117531904185287412410451974067277848831508952276766145974976964137369199614175369892886839822494693407783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (461363642761312117531904185287412410451974067277848831508952276766145974976964137369199614175369892886839822494693407783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (464771867477482187119115908352973686178434316499355608085875422637987107198389284046549187550598821440977903078628802006751612 : Int) * 461363642761312117531904185287412410451974067277848831508952276766145974976964137369199614175369892886839822494693407783203125 = (464771867477482187119115908352973686178434316499355608085875422637987107198389284046549187550598821440977903078628802006751612 : Int) * 461363642761312117531904185287412410451974067277848831508952276766145974976964137369199614175369892886839822494693407783203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082F04LogY ^ 2) * q11EdgeS002G023082F04LogH1)) = q11EdgeS002G023082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F04LogY ^ 2) 0 5 q11EdgeS002G023082F04LogH1 q11EdgeS002G023082F04LogH0 q11EdgeS002G023082F04LogH1_exact hBridge32
theorem q11EdgeS002G023082F04LogP0_exact : (q11EdgeS002G023082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G023082F04LogP0 := by
  have hBridge1 : q11EdgeS002G023082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G023082F04LogP1_exact : (q11EdgeS002G023082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G023082F04LogP1 := by
  have hBridge1 : q11EdgeS002G023082F04LogP1 = N3.frac (80263283939449386703489) (3669965879756351785540225) := rfl
  have hBridge2 : q11EdgeS002G023082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082F04LogY = N3.frac (-283307754817) (1915715500735) := rfl
  have hInt4 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283307754817 : Int) * (-283307754817 : Int) * (3669965879756351785540225 : Int) = (80263283939449386703489 : Int) * 1915715500735 * 1915715500735 := rfl
  have hBridge8 : (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) = N3.frac (80263283939449386703489) (3669965879756351785540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F04LogY ^ 2) = (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) := pow_two q11EdgeS002G023082F04LogY
  have hBridge10 : (q11EdgeS002G023082F04LogY ^ 2) = N3.frac (80263283939449386703489) (3669965879756351785540225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80263283939449386703489 : Int) * (3669965879756351785540225 : Int) = (80263283939449386703489 : Int) * 1 * 3669965879756351785540225 := rfl
  have hBridge15 : (q11EdgeS002G023082F04LogP0 * (q11EdgeS002G023082F04LogY ^ 2)) = N3.frac (80263283939449386703489) (3669965879756351785540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80263283939449386703489 : Int) * 3669965879756351785540225 = (80263283939449386703489 : Int) * 3669965879756351785540225 := rfl
  have hBridge19 : (q11EdgeS002G023082F04LogP0 * (q11EdgeS002G023082F04LogY ^ 2)) = q11EdgeS002G023082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F04LogY ^ 2) 0 q11EdgeS002G023082F04LogP0 q11EdgeS002G023082F04LogP1 q11EdgeS002G023082F04LogP0_exact hBridge19
theorem q11EdgeS002G023082F04LogP2_exact : (q11EdgeS002G023082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G023082F04LogP2 := by
  have hBridge1 : q11EdgeS002G023082F04LogP2 = N3.frac (6442194748744673860882299566335614710404773121) (13468649558575813132478770687455436511395093050625) := rfl
  have hBridge2 : q11EdgeS002G023082F04LogP1 = N3.frac (80263283939449386703489) (3669965879756351785540225) := rfl
  have hBridge3 : q11EdgeS002G023082F04LogY = N3.frac (-283307754817) (1915715500735) := rfl
  have hInt4 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283307754817 : Int) * (-283307754817 : Int) * (3669965879756351785540225 : Int) = (80263283939449386703489 : Int) * 1915715500735 * 1915715500735 := rfl
  have hBridge8 : (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) = N3.frac (80263283939449386703489) (3669965879756351785540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F04LogY ^ 2) = (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) := pow_two q11EdgeS002G023082F04LogY
  have hBridge10 : (q11EdgeS002G023082F04LogY ^ 2) = N3.frac (80263283939449386703489) (3669965879756351785540225) := hBridge9.trans hBridge8
  have hInt11 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13468649558575813132478770687455436511395093050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80263283939449386703489 : Int) * (80263283939449386703489 : Int) * (13468649558575813132478770687455436511395093050625 : Int) = (6442194748744673860882299566335614710404773121 : Int) * 3669965879756351785540225 * 3669965879756351785540225 := rfl
  have hBridge15 : (q11EdgeS002G023082F04LogP1 * (q11EdgeS002G023082F04LogY ^ 2)) = N3.frac (6442194748744673860882299566335614710404773121) (13468649558575813132478770687455436511395093050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13468649558575813132478770687455436511395093050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13468649558575813132478770687455436511395093050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6442194748744673860882299566335614710404773121 : Int) * 13468649558575813132478770687455436511395093050625 = (6442194748744673860882299566335614710404773121 : Int) * 13468649558575813132478770687455436511395093050625 := rfl
  have hBridge19 : (q11EdgeS002G023082F04LogP1 * (q11EdgeS002G023082F04LogY ^ 2)) = q11EdgeS002G023082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F04LogY ^ 2) 1 q11EdgeS002G023082F04LogP1 q11EdgeS002G023082F04LogP2 q11EdgeS002G023082F04LogP1_exact hBridge19
theorem q11EdgeS002G023082F04LogP3_exact : (q11EdgeS002G023082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G023082F04LogP3 := by
  have hBridge1 : q11EdgeS002G023082F04LogP3 = N3.frac (517071706311723558571319910759340332060468898805823420000697144119169) (49429484326368683173321574643185203663426726591802234282824728258898890625) := rfl
  have hBridge2 : q11EdgeS002G023082F04LogP2 = N3.frac (6442194748744673860882299566335614710404773121) (13468649558575813132478770687455436511395093050625) := rfl
  have hBridge3 : q11EdgeS002G023082F04LogY = N3.frac (-283307754817) (1915715500735) := rfl
  have hInt4 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283307754817 : Int) * (-283307754817 : Int) * (3669965879756351785540225 : Int) = (80263283939449386703489 : Int) * 1915715500735 * 1915715500735 := rfl
  have hBridge8 : (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) = N3.frac (80263283939449386703489) (3669965879756351785540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F04LogY ^ 2) = (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) := pow_two q11EdgeS002G023082F04LogY
  have hBridge10 : (q11EdgeS002G023082F04LogY ^ 2) = N3.frac (80263283939449386703489) (3669965879756351785540225) := hBridge9.trans hBridge8
  have hInt11 : (13468649558575813132478770687455436511395093050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49429484326368683173321574643185203663426726591802234282824728258898890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6442194748744673860882299566335614710404773121 : Int) * (80263283939449386703489 : Int) * (49429484326368683173321574643185203663426726591802234282824728258898890625 : Int) = (517071706311723558571319910759340332060468898805823420000697144119169 : Int) * 13468649558575813132478770687455436511395093050625 * 3669965879756351785540225 := rfl
  have hBridge15 : (q11EdgeS002G023082F04LogP2 * (q11EdgeS002G023082F04LogY ^ 2)) = N3.frac (517071706311723558571319910759340332060468898805823420000697144119169) (49429484326368683173321574643185203663426726591802234282824728258898890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49429484326368683173321574643185203663426726591802234282824728258898890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49429484326368683173321574643185203663426726591802234282824728258898890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (517071706311723558571319910759340332060468898805823420000697144119169 : Int) * 49429484326368683173321574643185203663426726591802234282824728258898890625 = (517071706311723558571319910759340332060468898805823420000697144119169 : Int) * 49429484326368683173321574643185203663426726591802234282824728258898890625 := rfl
  have hBridge19 : (q11EdgeS002G023082F04LogP2 * (q11EdgeS002G023082F04LogY ^ 2)) = q11EdgeS002G023082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F04LogY ^ 2) 2 q11EdgeS002G023082F04LogP2 q11EdgeS002G023082F04LogP3 q11EdgeS002G023082F04LogP2_exact hBridge19
theorem q11EdgeS002G023082F04LogP4_exact : (q11EdgeS002G023082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G023082F04LogP4 := by
  have hBridge1 : q11EdgeS002G023082F04LogP4 = N3.frac (41501873180753451575652204983901299833699729756971359923657965371813610699404261099484080641) (181404520931724445948833141291495056550133401346612231457422078087465046780900091257402168812890625) := rfl
  have hBridge2 : q11EdgeS002G023082F04LogP3 = N3.frac (517071706311723558571319910759340332060468898805823420000697144119169) (49429484326368683173321574643185203663426726591802234282824728258898890625) := rfl
  have hBridge3 : q11EdgeS002G023082F04LogY = N3.frac (-283307754817) (1915715500735) := rfl
  have hInt4 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283307754817 : Int) * (-283307754817 : Int) * (3669965879756351785540225 : Int) = (80263283939449386703489 : Int) * 1915715500735 * 1915715500735 := rfl
  have hBridge8 : (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) = N3.frac (80263283939449386703489) (3669965879756351785540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F04LogY ^ 2) = (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) := pow_two q11EdgeS002G023082F04LogY
  have hBridge10 : (q11EdgeS002G023082F04LogY ^ 2) = N3.frac (80263283939449386703489) (3669965879756351785540225) := hBridge9.trans hBridge8
  have hInt11 : (49429484326368683173321574643185203663426726591802234282824728258898890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181404520931724445948833141291495056550133401346612231457422078087465046780900091257402168812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (517071706311723558571319910759340332060468898805823420000697144119169 : Int) * (80263283939449386703489 : Int) * (181404520931724445948833141291495056550133401346612231457422078087465046780900091257402168812890625 : Int) = (41501873180753451575652204983901299833699729756971359923657965371813610699404261099484080641 : Int) * 49429484326368683173321574643185203663426726591802234282824728258898890625 * 3669965879756351785540225 := rfl
  have hBridge15 : (q11EdgeS002G023082F04LogP3 * (q11EdgeS002G023082F04LogY ^ 2)) = N3.frac (41501873180753451575652204983901299833699729756971359923657965371813610699404261099484080641) (181404520931724445948833141291495056550133401346612231457422078087465046780900091257402168812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181404520931724445948833141291495056550133401346612231457422078087465046780900091257402168812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181404520931724445948833141291495056550133401346612231457422078087465046780900091257402168812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41501873180753451575652204983901299833699729756971359923657965371813610699404261099484080641 : Int) * 181404520931724445948833141291495056550133401346612231457422078087465046780900091257402168812890625 = (41501873180753451575652204983901299833699729756971359923657965371813610699404261099484080641 : Int) * 181404520931724445948833141291495056550133401346612231457422078087465046780900091257402168812890625 := rfl
  have hBridge19 : (q11EdgeS002G023082F04LogP3 * (q11EdgeS002G023082F04LogY ^ 2)) = q11EdgeS002G023082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F04LogY ^ 2) 3 q11EdgeS002G023082F04LogP3 q11EdgeS002G023082F04LogP4 q11EdgeS002G023082F04LogP3_exact hBridge19
theorem q11EdgeS002G023082F04LogP5_exact : (q11EdgeS002G023082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G023082F04LogP5 := by
  have hBridge1 : q11EdgeS002G023082F04LogP5 = N3.frac (3331076631125833743748177200379141889796304391798168231709680156709583522711888819483930751490613114576892832056449) (665748402252975638574176313546049654331852910934846798714216849590398232289991540215295258550317305753015616875459462890625) := rfl
  have hBridge2 : q11EdgeS002G023082F04LogP4 = N3.frac (41501873180753451575652204983901299833699729756971359923657965371813610699404261099484080641) (181404520931724445948833141291495056550133401346612231457422078087465046780900091257402168812890625) := rfl
  have hBridge3 : q11EdgeS002G023082F04LogY = N3.frac (-283307754817) (1915715500735) := rfl
  have hInt4 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283307754817 : Int) * (-283307754817 : Int) * (3669965879756351785540225 : Int) = (80263283939449386703489 : Int) * 1915715500735 * 1915715500735 := rfl
  have hBridge8 : (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) = N3.frac (80263283939449386703489) (3669965879756351785540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F04LogY ^ 2) = (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) := pow_two q11EdgeS002G023082F04LogY
  have hBridge10 : (q11EdgeS002G023082F04LogY ^ 2) = N3.frac (80263283939449386703489) (3669965879756351785540225) := hBridge9.trans hBridge8
  have hInt11 : (181404520931724445948833141291495056550133401346612231457422078087465046780900091257402168812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (665748402252975638574176313546049654331852910934846798714216849590398232289991540215295258550317305753015616875459462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41501873180753451575652204983901299833699729756971359923657965371813610699404261099484080641 : Int) * (80263283939449386703489 : Int) * (665748402252975638574176313546049654331852910934846798714216849590398232289991540215295258550317305753015616875459462890625 : Int) = (3331076631125833743748177200379141889796304391798168231709680156709583522711888819483930751490613114576892832056449 : Int) * 181404520931724445948833141291495056550133401346612231457422078087465046780900091257402168812890625 * 3669965879756351785540225 := rfl
  have hBridge15 : (q11EdgeS002G023082F04LogP4 * (q11EdgeS002G023082F04LogY ^ 2)) = N3.frac (3331076631125833743748177200379141889796304391798168231709680156709583522711888819483930751490613114576892832056449) (665748402252975638574176313546049654331852910934846798714216849590398232289991540215295258550317305753015616875459462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (665748402252975638574176313546049654331852910934846798714216849590398232289991540215295258550317305753015616875459462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (665748402252975638574176313546049654331852910934846798714216849590398232289991540215295258550317305753015616875459462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3331076631125833743748177200379141889796304391798168231709680156709583522711888819483930751490613114576892832056449 : Int) * 665748402252975638574176313546049654331852910934846798714216849590398232289991540215295258550317305753015616875459462890625 = (3331076631125833743748177200379141889796304391798168231709680156709583522711888819483930751490613114576892832056449 : Int) * 665748402252975638574176313546049654331852910934846798714216849590398232289991540215295258550317305753015616875459462890625 := rfl
  have hBridge19 : (q11EdgeS002G023082F04LogP4 * (q11EdgeS002G023082F04LogY ^ 2)) = q11EdgeS002G023082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F04LogY ^ 2) 4 q11EdgeS002G023082F04LogP4 q11EdgeS002G023082F04LogP5 q11EdgeS002G023082F04LogP4_exact hBridge19
theorem q11EdgeS002G023082F04LogP6_exact : (q11EdgeS002G023082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G023082F04LogP6 := by
  have hBridge1 : q11EdgeS002G023082F04LogP6 = N3.frac (267363149468117300558898194824566836868920837846579230518128593743531975729974464273643857032801287343102610328207788285882891920873250561) (2443273920770727312550053357648214600641653460715658349427999543922447869426347005212142536905746049656154602860102118713313208063385566855712890625) := rfl
  have hBridge2 : q11EdgeS002G023082F04LogP5 = N3.frac (3331076631125833743748177200379141889796304391798168231709680156709583522711888819483930751490613114576892832056449) (665748402252975638574176313546049654331852910934846798714216849590398232289991540215295258550317305753015616875459462890625) := rfl
  have hBridge3 : q11EdgeS002G023082F04LogY = N3.frac (-283307754817) (1915715500735) := rfl
  have hInt4 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283307754817 : Int) * (-283307754817 : Int) * (3669965879756351785540225 : Int) = (80263283939449386703489 : Int) * 1915715500735 * 1915715500735 := rfl
  have hBridge8 : (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) = N3.frac (80263283939449386703489) (3669965879756351785540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F04LogY ^ 2) = (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) := pow_two q11EdgeS002G023082F04LogY
  have hBridge10 : (q11EdgeS002G023082F04LogY ^ 2) = N3.frac (80263283939449386703489) (3669965879756351785540225) := hBridge9.trans hBridge8
  have hInt11 : (665748402252975638574176313546049654331852910934846798714216849590398232289991540215295258550317305753015616875459462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2443273920770727312550053357648214600641653460715658349427999543922447869426347005212142536905746049656154602860102118713313208063385566855712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3331076631125833743748177200379141889796304391798168231709680156709583522711888819483930751490613114576892832056449 : Int) * (80263283939449386703489 : Int) * (2443273920770727312550053357648214600641653460715658349427999543922447869426347005212142536905746049656154602860102118713313208063385566855712890625 : Int) = (267363149468117300558898194824566836868920837846579230518128593743531975729974464273643857032801287343102610328207788285882891920873250561 : Int) * 665748402252975638574176313546049654331852910934846798714216849590398232289991540215295258550317305753015616875459462890625 * 3669965879756351785540225 := rfl
  have hBridge15 : (q11EdgeS002G023082F04LogP5 * (q11EdgeS002G023082F04LogY ^ 2)) = N3.frac (267363149468117300558898194824566836868920837846579230518128593743531975729974464273643857032801287343102610328207788285882891920873250561) (2443273920770727312550053357648214600641653460715658349427999543922447869426347005212142536905746049656154602860102118713313208063385566855712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2443273920770727312550053357648214600641653460715658349427999543922447869426347005212142536905746049656154602860102118713313208063385566855712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2443273920770727312550053357648214600641653460715658349427999543922447869426347005212142536905746049656154602860102118713313208063385566855712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (267363149468117300558898194824566836868920837846579230518128593743531975729974464273643857032801287343102610328207788285882891920873250561 : Int) * 2443273920770727312550053357648214600641653460715658349427999543922447869426347005212142536905746049656154602860102118713313208063385566855712890625 = (267363149468117300558898194824566836868920837846579230518128593743531975729974464273643857032801287343102610328207788285882891920873250561 : Int) * 2443273920770727312550053357648214600641653460715658349427999543922447869426347005212142536905746049656154602860102118713313208063385566855712890625 := rfl
  have hBridge19 : (q11EdgeS002G023082F04LogP5 * (q11EdgeS002G023082F04LogY ^ 2)) = q11EdgeS002G023082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F04LogY ^ 2) 5 q11EdgeS002G023082F04LogP5 q11EdgeS002G023082F04LogP6 q11EdgeS002G023082F04LogP5_exact hBridge19
def q11EdgeS002G023082F04LogPositive : QI := ⟨((4245132883591 : Rat) / 1099511627776), ((2122566441833 : Rat) / 549755813888)⟩
theorem q11EdgeS002G023082F04LogPositive_exact : logPos q11EdgeS002G023082F04LogArgument q11EdgeS002G023082F04LogK = q11EdgeS002G023082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G023082F04LogArgument q11EdgeS002G023082F04LogK q11EdgeS002G023082F04LogDown q11EdgeS002G023082F04LogUp q11EdgeS002G023082F04LogY q11EdgeS002G023082F04LogH0 q11EdgeS002G023082F04LogP6 q11EdgeS002G023082F04LogPositive
    q11EdgeS002G023082F04LogDown_exact q11EdgeS002G023082F04LogUp_exact q11EdgeS002G023082F04LogY_exact q11EdgeS002G023082F04LogH0_exact q11EdgeS002G023082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F04LogDown = N3.frac (816203872959) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G023082F04LogUp = N3.frac (12753185515) (17179869184) := rfl
  have hBridge6 : q11EdgeS002G023082F04LogY = N3.frac (-283307754817) (1915715500735) := rfl
  have hBridge7 : q11EdgeS002G023082F04LogH0 = N3.frac (464771867477482187119115908352973686178434316499355608085875422637987107198389284046549187550598821440977903078628802006751612) (461363642761312117531904185287412410451974067277848831508952276766145974976964137369199614175369892886839822494693407783203125) := rfl
  have hBridge8 : q11EdgeS002G023082F04LogP6 = N3.frac (267363149468117300558898194824566836868920837846579230518128593743531975729974464273643857032801287343102610328207788285882891920873250561) (2443273920770727312550053357648214600641653460715658349427999543922447869426347005212142536905746049656154602860102118713313208063385566855712890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (816203872959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816203872958 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G023082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1915715500735 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915715500734 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-283307754817 : Int) * 1 < (0 : Int) * 1915715500735 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283307754816 rfl
  have hBridge16 : q11EdgeS002G023082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G023082F04LogY) = N3.frac (283307754817) (1915715500735) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-283307754817) (1915715500735))
  have hInt18 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (461363642761312117531904185287412410451974067277848831508952276766145974976964137369199614175369892886839822494693407783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (883841481913410701323254998655917485781456847964418752627807156520275642949099632510373564436137538455555665242160098571702520931591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-283307754817 : Int) * (464771867477482187119115908352973686178434316499355608085875422637987107198389284046549187550598821440977903078628802006751612 : Int) * (883841481913410701323254998655917485781456847964418752627807156520275642949099632510373564436137538455555665242160098571702520931591796875 : Int) = (-131673474277149739736827405337468511376692571051738416354087136917529102716568367061979926841515599686329730402114958111483223271115515004 : Int) * 1915715500735 * 461363642761312117531904185287412410451974067277848831508952276766145974976964137369199614175369892886839822494693407783203125 := rfl
  have hBridge22 : (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogH0) = N3.frac (-131673474277149739736827405337468511376692571051738416354087136917529102716568367061979926841515599686329730402114958111483223271115515004) (883841481913410701323254998655917485781456847964418752627807156520275642949099632510373564436137538455555665242160098571702520931591796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (883841481913410701323254998655917485781456847964418752627807156520275642949099632510373564436137538455555665242160098571702520931591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (883841481913410701323254998655917485781456847964418752627807156520275642949099632510373564436137538455555665242160098571702520931591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-131673474277149739736827405337468511376692571051738416354087136917529102716568367061979926841515599686329730402114958111483223271115515004 : Int) * (883841481913410701323254998655917485781456847964418752627807156520275642949099632510373564436137538455555665242160098571702520931591796875 : Int) = (-263346948554299479473654810674937022753385142103476832708174273835058205433136734123959853683031199372659460804229916222966446542231030008 : Int) * 1 * 883841481913410701323254998655917485781456847964418752627807156520275642949099632510373564436137538455555665242160098571702520931591796875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogH0)) = N3.frac (-263346948554299479473654810674937022753385142103476832708174273835058205433136734123959853683031199372659460804229916222966446542231030008) (883841481913410701323254998655917485781456847964418752627807156520275642949099632510373564436137538455555665242160098571702520931591796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2443273920770727312550053357648214600641653460715658349427999543922447869426347005212142536905746049656154602860102118713313208063385566855712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4680617722562060590691966317798017475646963211793243086329643747114743846185028250291847294990584511015788389592715593504109226296037920828363839759066162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283307754817 : Int) * (267363149468117300558898194824566836868920837846579230518128593743531975729974464273643857032801287343102610328207788285882891920873250561 : Int) * (4680617722562060590691966317798017475646963211793243086329643747114743846185028250291847294990584511015788389592715593504109226296037920828363839759066162109375 : Int) = (75746053596614300145336226847022279747889460696020882901794499509969557159707200122108419843427068241281679682936583982726755046693669034469595702337 : Int) * 1915715500735 * 2443273920770727312550053357648214600641653460715658349427999543922447869426347005212142536905746049656154602860102118713313208063385566855712890625 := rfl
  have hBridge32 : ((-q11EdgeS002G023082F04LogY) * q11EdgeS002G023082F04LogP6) = N3.frac (75746053596614300145336226847022279747889460696020882901794499509969557159707200122108419843427068241281679682936583982726755046693669034469595702337) (4680617722562060590691966317798017475646963211793243086329643747114743846185028250291847294990584511015788389592715593504109226296037920828363839759066162109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1915715500735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-283307754817 : Int) * (-283307754817 : Int) * (3669965879756351785540225 : Int) = (80263283939449386703489 : Int) * 1915715500735 * 1915715500735 := rfl
  have hBridge37 : (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) = N3.frac (80263283939449386703489) (3669965879756351785540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G023082F04LogY ^ 2) = (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogY) := pow_two q11EdgeS002G023082F04LogY
  have hBridge39 : (q11EdgeS002G023082F04LogY ^ 2) = N3.frac (80263283939449386703489) (3669965879756351785540225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3669965879756351785540225 - (80263283939449386703489 : Int) * 1) * (3669965879756351785540225 : Int) = (3589702595816902398836736 : Int) * 1 * 3669965879756351785540225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G023082F04LogY ^ 2)) = N3.frac (3589702595816902398836736) (3669965879756351785540225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4680617722562060590691966317798017475646963211793243086329643747114743846185028250291847294990584511015788389592715593504109226296037920828363839759066162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3669965879756351785540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4578251171594845868120258613278494818132023254832258644146018172808924967750983782107207778922227111605640218644920675301948042267505234131392502169600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3589702595816902398836736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (75746053596614300145336226847022279747889460696020882901794499509969557159707200122108419843427068241281679682936583982726755046693669034469595702337 : Int) * 3669965879756351785540225 * (4578251171594845868120258613278494818132023254832258644146018172808924967750983782107207778922227111605640218644920675301948042267505234131392502169600000000000 : Int) = (75746053596614300145336226847022279747889460696020882901794499509969557159707200122108419843427068241281679682936583982726755046693669034469595702337 : Int) * 4680617722562060590691966317798017475646963211793243086329643747114743846185028250291847294990584511015788389592715593504109226296037920828363839759066162109375 * (3589702595816902398836736 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G023082F04LogY) * q11EdgeS002G023082F04LogP6) / ((1 : Rat) - (q11EdgeS002G023082F04LogY ^ 2))) = N3.frac (75746053596614300145336226847022279747889460696020882901794499509969557159707200122108419843427068241281679682936583982726755046693669034469595702337) (4578251171594845868120258613278494818132023254832258644146018172808924967750983782107207778922227111605640218644920675301948042267505234131392502169600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4578251171594845868120258613278494818132023254832258644146018172808924967750983782107207778922227111605640218644920675301948042267505234131392502169600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2289125585797422934060129306639247409066011627416129322073009086404462483875491891053603889461113555802820109322460337650974021133752617065696251084800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (75746053596614300145336226847022279747889460696020882901794499509969557159707200122108419843427068241281679682936583982726755046693669034469595702337 : Int) * (2289125585797422934060129306639247409066011627416129322073009086404462483875491891053603889461113555802820109322460337650974021133752617065696251084800000000000 : Int) = (75746053596614300145336226847022279747889460696020882901794499509969557159707200122108419843427068241281679682936583982726755046693669034469595702337 : Int) * 1 * 4578251171594845868120258613278494818132023254832258644146018172808924967750983782107207778922227111605640218644920675301948042267505234131392502169600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G023082F04LogY) * q11EdgeS002G023082F04LogP6) / ((1 : Rat) - (q11EdgeS002G023082F04LogY ^ 2)))) = N3.frac (75746053596614300145336226847022279747889460696020882901794499509969557159707200122108419843427068241281679682936583982726755046693669034469595702337) (2289125585797422934060129306639247409066011627416129322073009086404462483875491891053603889461113555802820109322460337650974021133752617065696251084800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G023082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G023082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G023082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G023082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((12753185515 : Int) * 1099511627776 - (816203872959 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G023082F04LogUp - q11EdgeS002G023082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816203872959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (816203872959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (816203872959 : Int) = (1 : Int) * 1099511627776 * (816203872959 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G023082F04LogUp - q11EdgeS002G023082F04LogDown) / q11EdgeS002G023082F04LogDown) = N3.frac (1) (816203872959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (883841481913410701323254998655917485781456847964418752627807156520275642949099632510373564436137538455555665242160098571702520931591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2289125585797422934060129306639247409066011627416129322073009086404462483875491891053603889461113555802820109322460337650974021133752617065696251084800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (105757602063840939553577973966733230298849737186625174679773019791886166755047725366676499693103446278090289050697667599474999776379370908435166800117760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-263346948554299479473654810674937022753385142103476832708174273835058205433136734123959853683031199372659460804229916222966446542231030008 : Int) * 2289125585797422934060129306639247409066011627416129322073009086404462483875491891053603889461113555802820109322460337650974021133752617065696251084800000000000 - (75746053596614300145336226847022279747889460696020882901794499509969557159707200122108419843427068241281679682936583982726755046693669034469595702337 : Int) * 883841481913410701323254998655917485781456847964418752627807156520275642949099632510373564436137538455555665242160098571702520931591796875) * (105757602063840939553577973966733230298849737186625174679773019791886166755047725366676499693103446278090289050697667599474999776379370908435166800117760000000000 : Int) = (-31511240831027104138632569278440062145694455114166477576402549041322780264362215112583840238669733528344364863010924269646979028400110134619509511309341398407099 : Int) * 883841481913410701323254998655917485781456847964418752627807156520275642949099632510373564436137538455555665242160098571702520931591796875 * 2289125585797422934060129306639247409066011627416129322073009086404462483875491891053603889461113555802820109322460337650974021133752617065696251084800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082F04LogY) * q11EdgeS002G023082F04LogP6) / ((1 : Rat) - (q11EdgeS002G023082F04LogY ^ 2))))) = N3.frac (-31511240831027104138632569278440062145694455114166477576402549041322780264362215112583840238669733528344364863010924269646979028400110134619509511309341398407099) (105757602063840939553577973966733230298849737186625174679773019791886166755047725366676499693103446278090289050697667599474999776379370908435166800117760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G023082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (105757602063840939553577973966733230298849737186625174679773019791886166755047725366676499693103446278090289050697667599474999776379370908435166800117760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5163945413273483376639549510094396010686022323565682357410791982025691736086314715169750961577316712797377395053597050755615223456023970138435878912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-31511240831027104138632569278440062145694455114166477576402549041322780264362215112583840238669733528344364863010924269646979028400110134619509511309341398407099 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 105757602063840939553577973966733230298849737186625174679773019791886166755047725366676499693103446278090289050697667599474999776379370908435166800117760000000000) * (5163945413273483376639549510094396010686022323565682357410791982025691736086314715169750961577316712797377395053597050755615223456023970138435878912000000000000000000000 : Int) = (19937610416453364181985832823598072612859644402346082837415706458596718002511780373318232164593635561371005936781772035518020045255727805505871624925555652741668481026449 : Int) * 105757602063840939553577973966733230298849737186625174679773019791886166755047725366676499693103446278090289050697667599474999776379370908435166800117760000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082F04LogY) * q11EdgeS002G023082F04LogP6) / ((1 : Rat) - (q11EdgeS002G023082F04LogY ^ 2))))) + ((q11EdgeS002G023082F04LogK : Rat) * L2.lo)) = N3.frac (19937610416453364181985832823598072612859644402346082837415706458596718002511780373318232164593635561371005936781772035518020045255727805505871624925555652741668481026449) (5163945413273483376639549510094396010686022323565682357410791982025691736086314715169750961577316712797377395053597050755615223456023970138435878912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (883841481913410701323254998655917485781456847964418752627807156520275642949099632510373564436137538455555665242160098571702520931591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2289125585797422934060129306639247409066011627416129322073009086404462483875491891053603889461113555802820109322460337650974021133752617065696251084800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (528788010319204697767889869833666151494248685933125873398865098959430833775238626833382498465517231390451445253488337997374998881896854542175834000588800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-263346948554299479473654810674937022753385142103476832708174273835058205433136734123959853683031199372659460804229916222966446542231030008 : Int) * 2289125585797422934060129306639247409066011627416129322073009086404462483875491891053603889461113555802820109322460337650974021133752617065696251084800000000000 + (75746053596614300145336226847022279747889460696020882901794499509969557159707200122108419843427068241281679682936583982726755046693669034469595702337 : Int) * 883841481913410701323254998655917485781456847964418752627807156520275642949099632510373564436137538455555665242160098571702520931591796875) * (528788010319204697767889869833666151494248685933125873398865098959430833775238626833382498465517231390451445253488337997374998881896854542175834000588800000000000 : Int) = (-157556204120140843931527039725054973925147982327307457040451097305984842548205140155134474736934577674058518787582485334718193341980789841525072462621753777555801 : Int) * 883841481913410701323254998655917485781456847964418752627807156520275642949099632510373564436137538455555665242160098571702520931591796875 * 2289125585797422934060129306639247409066011627416129322073009086404462483875491891053603889461113555802820109322460337650974021133752617065696251084800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082F04LogY) * q11EdgeS002G023082F04LogP6) / ((1 : Rat) - (q11EdgeS002G023082F04LogY ^ 2))))) = N3.frac (-157556204120140843931527039725054973925147982327307457040451097305984842548205140155134474736934577674058518787582485334718193341980789841525072462621753777555801) (528788010319204697767889869833666151494248685933125873398865098959430833775238626833382498465517231390451445253488337997374998881896854542175834000588800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (528788010319204697767889869833666151494248685933125873398865098959430833775238626833382498465517231390451445253488337997374998881896854542175834000588800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816203872959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (528788010319204697767889869833666151494248685933125873398865098959430833775238626833382498465517231390451445253488337997374998881896854542175834000588800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-157556204120140843931527039725054973925147982327307457040451097305984842548205140155134474736934577674058518787582485334718193341980789841525072462621753777555801 : Int) * 816203872959 + (1 : Int) * 528788010319204697767889869833666151494248685933125873398865098959430833775238626833382498465517231390451445253488337997374998881896854542175834000588800000000000) * (528788010319204697767889869833666151494248685933125873398865098959430833775238626833382498465517231390451445253488337997374998881896854542175834000588800000000000 : Int) = (-157556204119492981273877328882857674017991384642689916404249723829430509398773786632383028394231188176032507581912161463704202678512143673897647656938553777555801 : Int) * 528788010319204697767889869833666151494248685933125873398865098959430833775238626833382498465517231390451445253488337997374998881896854542175834000588800000000000 * 816203872959 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082F04LogY) * q11EdgeS002G023082F04LogP6) / ((1 : Rat) - (q11EdgeS002G023082F04LogY ^ 2))))) + ((q11EdgeS002G023082F04LogUp - q11EdgeS002G023082F04LogDown) / q11EdgeS002G023082F04LogDown)) = N3.frac (-157556204119492981273877328882857674017991384642689916404249723829430509398773786632383028394231188176032507581912161463704202678512143673897647656938553777555801) (528788010319204697767889869833666151494248685933125873398865098959430833775238626833382498465517231390451445253488337997374998881896854542175834000588800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G023082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (528788010319204697767889869833666151494248685933125873398865098959430833775238626833382498465517231390451445253488337997374998881896854542175834000588800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5163945413273483376639549510094396010686022323565682357410791982025691736086314715169750961577316712797377395053597050755615223456023970138435878912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-157556204119492981273877328882857674017991384642689916404249723829430509398773786632383028394231188176032507581912161463704202678512143673897647656938553777555801 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 528788010319204697767889869833666151494248685933125873398865098959430833775238626833382498465517231390451445253488337997374998881896854542175834000588800000000000) * (5163945413273483376639549510094396010686022323565682357410791982025691736086314715169750961577316712797377395053597050755615223456023970138435878912000000000000000000000 : Int) = (19937610416801435856033276628004887699745271649876790536504852098174668658404656149922653627501535085069146676273330270604674353214803362411966838723402667797652358018671 : Int) * 528788010319204697767889869833666151494248685933125873398865098959430833775238626833382498465517231390451445253488337997374998881896854542175834000588800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082F04LogY) * q11EdgeS002G023082F04LogP6) / ((1 : Rat) - (q11EdgeS002G023082F04LogY ^ 2))))) + ((q11EdgeS002G023082F04LogUp - q11EdgeS002G023082F04LogDown) / q11EdgeS002G023082F04LogDown)) + ((q11EdgeS002G023082F04LogK : Rat) * L2.hi)) = N3.frac (19937610416801435856033276628004887699745271649876790536504852098174668658404656149922653627501535085069146676273330270604674353214803362411966838723402667797652358018671) (5163945413273483376639549510094396010686022323565682357410791982025691736086314715169750961577316712797377395053597050755615223456023970138435878912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5163945413273483376639549510094396010686022323565682357410791982025691736086314715169750961577316712797377395053597050755615223456023970138435878912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4245132883591 : Int) * 5163945413273483376639549510094396010686022323565682357410791982025691736086314715169750961577316712797377395053597050755615223456023970138435878912000000000000000000000 ≤ (19937610416453364181985832823598072612859644402346082837415706458596718002511780373318232164593635561371005936781772035518020045255727805505871624925555652741668481026449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2191011155523404843092384288512290487885034859450110280886758614414755202037675172968646958946410635329493587017068354593608485950867339434762834278108795544311299047424 rfl
  have hInt115 : (19937610416453364181985832823598072612859644402346082837415706458596718002511780373318232164593635561371005936781772035518020045255727805505871624925555652741668481026449 : Int) * 1099511627776 < ((4245132883591 : Int)+1) * 5163945413273483376639549510094396010686022323565682357410791982025691736086314715169750961577316712797377395053597050755615223456023970138435878912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2972934257750078533547165221582105522800987464115572076524033367610936534048639542201104002630906077467883808036528696162006737505156630703673044633891204455688700952575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082F04LogY) * q11EdgeS002G023082F04LogP6) / ((1 : Rat) - (q11EdgeS002G023082F04LogY ^ 2))))) + ((q11EdgeS002G023082F04LogK : Rat) * L2.lo))) = N3.frac (4245132883591) 1099511627776 := root129_rdn_cert (4245132883591 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5163945413273483376639549510094396010686022323565682357410791982025691736086314715169750961577316712797377395053597050755615223456023970138435878912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4245132883666 : Int)-1) * 5163945413273483376639549510094396010686022323565682357410791982025691736086314715169750961577316712797377395053597050755615223456023970138435878912000000000000000000000 < (19937610416801435856033276628004887699745271649876790536504852098174668658404656149922653627501535085069146676273330270604674353214803362411966838723402667797652358018671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2767903487907866606989138830977870968386281686351730537973287243496258547737966971022887472622785631427128023875841156564039916199560448104014323217721156473677410205695 rfl
  have hInt119 : (19937610416801435856033276628004887699745271649876790536504852098174668658404656149922653627501535085069146676273330270604674353214803362411966838723402667797652358018671 : Int) * 1099511627776 ≤ (4245132883666 : Int) * 5163945413273483376639549510094396010686022323565682357410791982025691736086314715169750961577316712797377395053597050755615223456023970138435878912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2396041925365616769650410679116525042299740637213951819437504738529433188348347744146863488954531081370249371177755894191575307256463522034421555694278843526322589794304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082F04LogY) * q11EdgeS002G023082F04LogP6) / ((1 : Rat) - (q11EdgeS002G023082F04LogY ^ 2))))) + ((q11EdgeS002G023082F04LogUp - q11EdgeS002G023082F04LogDown) / q11EdgeS002G023082F04LogDown)) + ((q11EdgeS002G023082F04LogK : Rat) * L2.hi))) = N3.frac (4245132883666) 1099511627776 := root129_rup_cert (4245132883666 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G023082F04LogPositive.lo = N3.frac (4245132883591) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G023082F04LogPositive.hi = N3.frac (2122566441833) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4245132883591 : Int) * 1099511627776 = (4245132883591 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082F04LogY) * q11EdgeS002G023082F04LogP6) / ((1 : Rat) - (q11EdgeS002G023082F04LogY ^ 2))))) + ((q11EdgeS002G023082F04LogK : Rat) * L2.lo))) = q11EdgeS002G023082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4245132883666 : Int) * 549755813888 = (2122566441833 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G023082F04LogY * q11EdgeS002G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082F04LogY) * q11EdgeS002G023082F04LogP6) / ((1 : Rat) - (q11EdgeS002G023082F04LogY ^ 2))))) + ((q11EdgeS002G023082F04LogUp - q11EdgeS002G023082F04LogDown) / q11EdgeS002G023082F04LogDown)) + ((q11EdgeS002G023082F04LogK : Rat) * L2.hi))) = q11EdgeS002G023082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G023082F04LogValue : QI := ⟨((4245132883591 : Rat) / 1099511627776), ((2122566441833 : Rat) / 549755813888)⟩
theorem q11EdgeS002G023082F04LogValue_exact : logI q11EdgeS002G023082F04LogArgument = q11EdgeS002G023082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G023082F04LogArgument q11EdgeS002G023082F04LogK q11EdgeS002G023082F04LogPositive q11EdgeS002G023082F04LogValue q11EdgeS002G023082F04LogK_exact q11EdgeS002G023082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F04LogArgument = N3.frac (1202813208543071223735529681652696916311542681) (25317416714321952595474113293215092025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25317416714321952595474113293215092025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25317416714321952595474113293215092024999999 rfl
  have hInt7 : (0 : Int) * 25317416714321952595474113293215092025000000 < (1202813208543071223735529681652696916311542681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1202813208543071223735529681652696916311542680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G023082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082F04LogPositive.lo = N3.frac (4245132883591) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G023082F04LogPositive.hi = N3.frac (2122566441833) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G023082F04LogValue.lo = N3.frac (4245132883591) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G023082F04LogValue.hi = N3.frac (2122566441833) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4245132883591 : Int) * 1099511627776 = (4245132883591 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G023082F04LogPositive.lo = q11EdgeS002G023082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2122566441833 : Int) * 549755813888 = (2122566441833 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G023082F04LogPositive.hi = q11EdgeS002G023082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G023082F04AtanMagnitude : Rat := ((34669634425703073280709 : Rat) / 910855274550000000000)
def q11EdgeS002G023082F04AtanReduced : Rat := ((910855274550000000000 : Rat) / 34669634425703073280709)
def q11EdgeS002G023082F04AtanRatio : Rat := ((910855274550000000000 : Rat) / 34669634425703073280709)
def q11EdgeS002G023082F04AtanDown : Rat := ((28886833743 : Rat) / 1099511627776)
def q11EdgeS002G023082F04AtanUp : Rat := ((1805427109 : Rat) / 68719476736)
def q11EdgeS002G023082F04AtanIndex : Nat := 0
theorem q11EdgeS002G023082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G023082F04AtanArgument = q11EdgeS002G023082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G023082F04AtanArgument = N3.frac (34669634425703073280709) (910855274550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt5 : (0 : Int) * 910855274550000000000 ≤ (34669634425703073280709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34669634425703073280709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G023082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G023082F04AtanMagnitude = N3.frac (34669634425703073280709) (910855274550000000000) := rfl
  have hInt8 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34669634425703073280709 : Int) * 910855274550000000000 = (34669634425703073280709 : Int) * 910855274550000000000 := rfl
  have hBridge11 : q11EdgeS002G023082F04AtanArgument = q11EdgeS002G023082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G023082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G023082F04AtanMagnitude = q11EdgeS002G023082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G023082F04AtanMagnitude = N3.frac (34669634425703073280709) (910855274550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt5 : (1 : Int) * 910855274550000000000 < (34669634425703073280709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33758779151153073280708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G023082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34669634425703073280709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34669634425703073280709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 910855274550000000000 * (34669634425703073280709 : Int) = (910855274550000000000 : Int) * 1 * (34669634425703073280709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G023082F04AtanMagnitude) = N3.frac (910855274550000000000) (34669634425703073280709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G023082F04AtanReduced = N3.frac (910855274550000000000) (34669634425703073280709) := rfl
  have hInt14 : (34669634425703073280709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34669634425703073280709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (910855274550000000000 : Int) * 34669634425703073280709 = (910855274550000000000 : Int) * 34669634425703073280709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G023082F04AtanMagnitude) = q11EdgeS002G023082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G023082F04AtanIndex_exact : atIdx q11EdgeS002G023082F04AtanReduced = q11EdgeS002G023082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G023082F04AtanReduced = N3.frac (910855274550000000000) (34669634425703073280709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34669634425703073280709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34669634425703073280708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (910855274550000000000 : Int) * 8 < (1 : Int) * 34669634425703073280709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27382792229303073280708 rfl
  have hBridge13 : q11EdgeS002G023082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G023082F04AtanIndex]
theorem q11EdgeS002G023082F04AtanRatio_exact : (q11EdgeS002G023082F04AtanReduced - (q11EdgeS002G023082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G023082F04AtanReduced * ((q11EdgeS002G023082F04AtanIndex : Rat) / 4)) = q11EdgeS002G023082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G023082F04AtanReduced = N3.frac (910855274550000000000) (34669634425703073280709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G023082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G023082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G023082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G023082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34669634425703073280709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34669634425703073280709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((910855274550000000000 : Int) * 1 - (0 : Int) * 34669634425703073280709) * (34669634425703073280709 : Int) = (910855274550000000000 : Int) * 34669634425703073280709 * 1 := rfl
  have hBridge16 : (q11EdgeS002G023082F04AtanReduced - ((q11EdgeS002G023082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (910855274550000000000) (34669634425703073280709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34669634425703073280709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (910855274550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34669634425703073280709 * 1 := rfl
  have hBridge22 : (q11EdgeS002G023082F04AtanReduced * ((q11EdgeS002G023082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G023082F04AtanReduced * ((q11EdgeS002G023082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34669634425703073280709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34669634425703073280709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (910855274550000000000 : Int) * 1 * (34669634425703073280709 : Int) = (910855274550000000000 : Int) * 34669634425703073280709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082F04AtanReduced - ((q11EdgeS002G023082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082F04AtanReduced * ((q11EdgeS002G023082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (910855274550000000000) (34669634425703073280709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G023082F04AtanRatio = N3.frac (910855274550000000000) (34669634425703073280709) := rfl
  have hInt35 : (34669634425703073280709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34669634425703073280709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (910855274550000000000 : Int) * 34669634425703073280709 = (910855274550000000000 : Int) * 34669634425703073280709 := rfl
  have hBridge38 : ((q11EdgeS002G023082F04AtanReduced - ((q11EdgeS002G023082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082F04AtanReduced * ((q11EdgeS002G023082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G023082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G023082F04AtanDown_exact : rdn q11EdgeS002G023082F04AtanRatio = q11EdgeS002G023082F04AtanDown := by
  have hBridge1 : q11EdgeS002G023082F04AtanRatio = N3.frac (910855274550000000000) (34669634425703073280709) := rfl
  have hInt2 : 0 < (34669634425703073280709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28886833743 : Int) * 34669634425703073280709 ≤ (910855274550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2951922156813547836213 rfl
  have hInt4 : (910855274550000000000 : Int) * 1099511627776 < ((28886833743 : Int)+1) * 34669634425703073280709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31717712268889525444495 rfl
  have hBridge5 : (rdn q11EdgeS002G023082F04AtanRatio) = N3.frac (28886833743) 1099511627776 := root129_rdn_cert (28886833743 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082F04AtanDown = N3.frac (28886833743) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28886833743 : Int) * 1099511627776 = (28886833743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G023082F04AtanRatio) = q11EdgeS002G023082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G023082F04AtanUp_exact : rup q11EdgeS002G023082F04AtanRatio = q11EdgeS002G023082F04AtanUp := by
  have hBridge1 : q11EdgeS002G023082F04AtanRatio = N3.frac (910855274550000000000) (34669634425703073280709) := rfl
  have hInt2 : 0 < (34669634425703073280709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28886833744 : Int)-1) * 34669634425703073280709 < (910855274550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2951922156813547836212 rfl
  have hInt4 : (910855274550000000000 : Int) * 1099511627776 ≤ (28886833744 : Int) * 34669634425703073280709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31717712268889525444496 rfl
  have hBridge5 : (rup q11EdgeS002G023082F04AtanRatio) = N3.frac (28886833744) 1099511627776 := root129_rup_cert (28886833744 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082F04AtanUp = N3.frac (1805427109) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28886833744 : Int) * 68719476736 = (1805427109 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G023082F04AtanRatio) = q11EdgeS002G023082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G023082F04AtanH0 : Rat := ((993937559930738091885185519345876642795431717909886036737932355262617110623548182923645679452077313727562835144587824523837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G023082F04AtanH1 : Rat := ((822014603175113509748121319233014668611170838081047987717444501485156809605144172779877943662626281 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G023082F04AtanH2 : Rat := ((135980184792099467311663696582661013305423479174298745650651339666534879357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G023082F04AtanH3 : Rat := ((16067892150365072452290889588046915133741011564871 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G023082F04AtanH4 : Rat := ((13290673973287659411257495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G023082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082F04AtanP1 : Rat := ((834449163695723390049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G023082F04AtanP2 : Rat := ((696305406792492170495852193435272992222401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G023082F04AtanP3 : Rat := ((581031464374805564477437802122442028346508653503103834278287649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G023082F04AtanP4 : Rat := ((484841219528458001685915006029103452935935435231630766884101536909028361437046204801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G023082F04AtanP5 : Rat := ((404575350160736411073294587832570275271849344783795527565823074172009089284284991322190478464201259425249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G023082F04AtanP6 : Rat := ((337597562593530947827823373435540383597394262346096735151026151048258760735560817404367981344747172868568316410936547585947201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G023082F04AtanH6_exact : hsum (-q11EdgeS002G023082F04AtanDown ^ 2) 6 0 = q11EdgeS002G023082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G023082F04AtanDown = N3.frac (28886833743) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28886833743 : Int) * (28886833743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (834449163695723390049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F04AtanDown ^ 2) = (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) := pow_two q11EdgeS002G023082F04AtanDown
  have hBridge8 : (q11EdgeS002G023082F04AtanDown ^ 2) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F04AtanDown ^ 2)) = N3.frac (-834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G023082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G023082F04AtanH5_exact : hsum (-q11EdgeS002G023082F04AtanDown ^ 2) 5 1 = q11EdgeS002G023082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G023082F04AtanDown = N3.frac (28886833743) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28886833743 : Int) * (28886833743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (834449163695723390049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F04AtanDown ^ 2) = (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) := pow_two q11EdgeS002G023082F04AtanDown
  have hBridge8 : (q11EdgeS002G023082F04AtanDown ^ 2) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F04AtanDown ^ 2)) = N3.frac (-834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-834449163695723390049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F04AtanDown ^ 2)) * q11EdgeS002G023082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082F04AtanDown ^ 2)) * q11EdgeS002G023082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082F04AtanDown ^ 2)) * q11EdgeS002G023082F04AtanH6)) = q11EdgeS002G023082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F04AtanDown ^ 2) 5 0 q11EdgeS002G023082F04AtanH6 q11EdgeS002G023082F04AtanH5 q11EdgeS002G023082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_017dbb9f145c11dd : q11EdgeS002G023082F04AtanH4 = N3.frac (13290673973287659411257495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G023082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F04AtanH4_exact : hsum (-q11EdgeS002G023082F04AtanDown ^ 2) 4 2 = q11EdgeS002G023082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G023082F04AtanDown = N3.frac (28886833743) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28886833743 : Int) * (28886833743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (834449163695723390049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F04AtanDown ^ 2) = (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) := pow_two q11EdgeS002G023082F04AtanDown
  have hBridge8 : (q11EdgeS002G023082F04AtanDown ^ 2) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F04AtanDown ^ 2)) = N3.frac (-834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F04AtanH4 = N3.frac (13290673973287659411257495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_017dbb9f145c11dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-834449163695723390049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-834449163695723390049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F04AtanDown ^ 2)) * q11EdgeS002G023082F04AtanH5) = N3.frac (-834449163695723390049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-834449163695723390049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290673973287659411257495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082F04AtanDown ^ 2)) * q11EdgeS002G023082F04AtanH5)) = N3.frac (13290673973287659411257495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290673973287659411257495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290673973287659411257495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082F04AtanDown ^ 2)) * q11EdgeS002G023082F04AtanH5)) = q11EdgeS002G023082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F04AtanDown ^ 2) 4 1 q11EdgeS002G023082F04AtanH5 q11EdgeS002G023082F04AtanH4 q11EdgeS002G023082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_17c37d7a9352d807 : q11EdgeS002G023082F04AtanH3 = N3.frac (16067892150365072452290889588046915133741011564871) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G023082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F04AtanH3_exact : hsum (-q11EdgeS002G023082F04AtanDown ^ 2) 3 3 = q11EdgeS002G023082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G023082F04AtanDown = N3.frac (28886833743) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28886833743 : Int) * (28886833743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (834449163695723390049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F04AtanDown ^ 2) = (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) := pow_two q11EdgeS002G023082F04AtanDown
  have hBridge8 : (q11EdgeS002G023082F04AtanDown ^ 2) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F04AtanDown ^ 2)) = N3.frac (-834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F04AtanH3 = N3.frac (16067892150365072452290889588046915133741011564871) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_17c37d7a9352d807
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F04AtanH4 = N3.frac (13290673973287659411257495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_017dbb9f145c11dd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-834449163695723390049 : Int) * (13290673973287659411257495 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1232265753551378278520510261742583210606629695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F04AtanDown ^ 2)) * q11EdgeS002G023082F04AtanH4) = N3.frac (-1232265753551378278520510261742583210606629695) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1232265753551378278520510261742583210606629695 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16067892150365072452290889588046915133741011564871 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082F04AtanDown ^ 2)) * q11EdgeS002G023082F04AtanH4)) = N3.frac (16067892150365072452290889588046915133741011564871) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16067892150365072452290889588046915133741011564871 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16067892150365072452290889588046915133741011564871 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082F04AtanDown ^ 2)) * q11EdgeS002G023082F04AtanH4)) = q11EdgeS002G023082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F04AtanDown ^ 2) 3 2 q11EdgeS002G023082F04AtanH4 q11EdgeS002G023082F04AtanH3 q11EdgeS002G023082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9398f31743aef4ec : q11EdgeS002G023082F04AtanH2 = N3.frac (135980184792099467311663696582661013305423479174298745650651339666534879357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G023082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F04AtanH2_exact : hsum (-q11EdgeS002G023082F04AtanDown ^ 2) 2 4 = q11EdgeS002G023082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G023082F04AtanDown = N3.frac (28886833743) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28886833743 : Int) * (28886833743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (834449163695723390049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F04AtanDown ^ 2) = (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) := pow_two q11EdgeS002G023082F04AtanDown
  have hBridge8 : (q11EdgeS002G023082F04AtanDown ^ 2) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F04AtanDown ^ 2)) = N3.frac (-834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F04AtanH2 = N3.frac (135980184792099467311663696582661013305423479174298745650651339666534879357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9398f31743aef4ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F04AtanH3 = N3.frac (16067892150365072452290889588046915133741011564871) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_17c37d7a9352d807
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-834449163695723390049 : Int) * (16067892150365072452290889588046915133741011564871 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-13407839167225213250042194908742482658556177024782824942467566599368679 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F04AtanDown ^ 2)) * q11EdgeS002G023082F04AtanH3) = N3.frac (-13407839167225213250042194908742482658556177024782824942467566599368679) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-13407839167225213250042194908742482658556177024782824942467566599368679 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135980184792099467311663696582661013305423479174298745650651339666534879357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082F04AtanDown ^ 2)) * q11EdgeS002G023082F04AtanH3)) = N3.frac (135980184792099467311663696582661013305423479174298745650651339666534879357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135980184792099467311663696582661013305423479174298745650651339666534879357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135980184792099467311663696582661013305423479174298745650651339666534879357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082F04AtanDown ^ 2)) * q11EdgeS002G023082F04AtanH3)) = q11EdgeS002G023082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F04AtanDown ^ 2) 2 3 q11EdgeS002G023082F04AtanH3 q11EdgeS002G023082F04AtanH2 q11EdgeS002G023082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_57bbb8f034c3fd70 : q11EdgeS002G023082F04AtanH1 = N3.frac (822014603175113509748121319233014668611170838081047987717444501485156809605144172779877943662626281) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G023082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F04AtanH1_exact : hsum (-q11EdgeS002G023082F04AtanDown ^ 2) 1 5 = q11EdgeS002G023082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G023082F04AtanDown = N3.frac (28886833743) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28886833743 : Int) * (28886833743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (834449163695723390049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F04AtanDown ^ 2) = (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) := pow_two q11EdgeS002G023082F04AtanDown
  have hBridge8 : (q11EdgeS002G023082F04AtanDown ^ 2) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F04AtanDown ^ 2)) = N3.frac (-834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F04AtanH1 = N3.frac (822014603175113509748121319233014668611170838081047987717444501485156809605144172779877943662626281) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57bbb8f034c3fd70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F04AtanH2 = N3.frac (135980184792099467311663696582661013305423479174298745650651339666534879357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9398f31743aef4ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-834449163695723390049 : Int) * (135980184792099467311663696582661013305423479174298745650651339666534879357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-113468551478957324654012547420965170290134342087776237388839175465928273467479659654153269318493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F04AtanDown ^ 2)) * q11EdgeS002G023082F04AtanH2) = N3.frac (-113468551478957324654012547420965170290134342087776237388839175465928273467479659654153269318493) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-113468551478957324654012547420965170290134342087776237388839175465928273467479659654153269318493 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822014603175113509748121319233014668611170838081047987717444501485156809605144172779877943662626281 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082F04AtanDown ^ 2)) * q11EdgeS002G023082F04AtanH2)) = N3.frac (822014603175113509748121319233014668611170838081047987717444501485156809605144172779877943662626281) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822014603175113509748121319233014668611170838081047987717444501485156809605144172779877943662626281 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822014603175113509748121319233014668611170838081047987717444501485156809605144172779877943662626281 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082F04AtanDown ^ 2)) * q11EdgeS002G023082F04AtanH2)) = q11EdgeS002G023082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F04AtanDown ^ 2) 1 4 q11EdgeS002G023082F04AtanH2 q11EdgeS002G023082F04AtanH1 q11EdgeS002G023082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_02278ac9daa93f46 : q11EdgeS002G023082F04AtanH0 = N3.frac (993937559930738091885185519345876642795431717909886036737932355262617110623548182923645679452077313727562835144587824523837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G023082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F04AtanH0_exact : hsum (-q11EdgeS002G023082F04AtanDown ^ 2) 0 6 = q11EdgeS002G023082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G023082F04AtanDown = N3.frac (28886833743) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28886833743 : Int) * (28886833743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (834449163695723390049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F04AtanDown ^ 2) = (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) := pow_two q11EdgeS002G023082F04AtanDown
  have hBridge8 : (q11EdgeS002G023082F04AtanDown ^ 2) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F04AtanDown ^ 2)) = N3.frac (-834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F04AtanH0 = N3.frac (993937559930738091885185519345876642795431717909886036737932355262617110623548182923645679452077313727562835144587824523837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_02278ac9daa93f46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F04AtanH1 = N3.frac (822014603175113509748121319233014668611170838081047987717444501485156809605144172779877943662626281) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57bbb8f034c3fd70
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-834449163695723390049 : Int) * (822014603175113509748121319233014668611170838081047987717444501485156809605144172779877943662626281 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-228643132721715132343361875282928821505012329365015701871497005532223852935677008767781560775751375259886064919960425923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F04AtanDown ^ 2)) * q11EdgeS002G023082F04AtanH1) = N3.frac (-228643132721715132343361875282928821505012329365015701871497005532223852935677008767781560775751375259886064919960425923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-228643132721715132343361875282928821505012329365015701871497005532223852935677008767781560775751375259886064919960425923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993937559930738091885185519345876642795431717909886036737932355262617110623548182923645679452077313727562835144587824523837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082F04AtanDown ^ 2)) * q11EdgeS002G023082F04AtanH1)) = N3.frac (993937559930738091885185519345876642795431717909886036737932355262617110623548182923645679452077313727562835144587824523837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993937559930738091885185519345876642795431717909886036737932355262617110623548182923645679452077313727562835144587824523837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993937559930738091885185519345876642795431717909886036737932355262617110623548182923645679452077313727562835144587824523837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082F04AtanDown ^ 2)) * q11EdgeS002G023082F04AtanH1)) = q11EdgeS002G023082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F04AtanDown ^ 2) 0 5 q11EdgeS002G023082F04AtanH1 q11EdgeS002G023082F04AtanH0 q11EdgeS002G023082F04AtanH1_exact hBridge33
theorem q11EdgeS002G023082F04AtanP0_exact : (q11EdgeS002G023082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G023082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G023082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_df7e7445441530f5 : q11EdgeS002G023082F04AtanP1 = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G023082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F04AtanP1_exact : (q11EdgeS002G023082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G023082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G023082F04AtanP1 = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df7e7445441530f5
  have hBridge2 : q11EdgeS002G023082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082F04AtanDown = N3.frac (28886833743) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28886833743 : Int) * (28886833743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (834449163695723390049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F04AtanDown ^ 2) = (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) := pow_two q11EdgeS002G023082F04AtanDown
  have hBridge10 : (q11EdgeS002G023082F04AtanDown ^ 2) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (834449163695723390049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (834449163695723390049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F04AtanP0 * (q11EdgeS002G023082F04AtanDown ^ 2)) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (834449163695723390049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (834449163695723390049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F04AtanP0 * (q11EdgeS002G023082F04AtanDown ^ 2)) = q11EdgeS002G023082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F04AtanDown ^ 2) 0 q11EdgeS002G023082F04AtanP0 q11EdgeS002G023082F04AtanP1 q11EdgeS002G023082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_79b1e30200741f60 : q11EdgeS002G023082F04AtanP2 = N3.frac (696305406792492170495852193435272992222401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G023082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F04AtanP2_exact : (q11EdgeS002G023082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G023082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G023082F04AtanP2 = N3.frac (696305406792492170495852193435272992222401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79b1e30200741f60
  have hBridge2 : q11EdgeS002G023082F04AtanP1 = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df7e7445441530f5
  have hBridge3 : q11EdgeS002G023082F04AtanDown = N3.frac (28886833743) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28886833743 : Int) * (28886833743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (834449163695723390049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F04AtanDown ^ 2) = (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) := pow_two q11EdgeS002G023082F04AtanDown
  have hBridge10 : (q11EdgeS002G023082F04AtanDown ^ 2) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (834449163695723390049 : Int) * (834449163695723390049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (696305406792492170495852193435272992222401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F04AtanP1 * (q11EdgeS002G023082F04AtanDown ^ 2)) = N3.frac (696305406792492170495852193435272992222401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (696305406792492170495852193435272992222401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (696305406792492170495852193435272992222401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F04AtanP1 * (q11EdgeS002G023082F04AtanDown ^ 2)) = q11EdgeS002G023082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F04AtanDown ^ 2) 1 q11EdgeS002G023082F04AtanP1 q11EdgeS002G023082F04AtanP2 q11EdgeS002G023082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2e86f2344e459116 : q11EdgeS002G023082F04AtanP3 = N3.frac (581031464374805564477437802122442028346508653503103834278287649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G023082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F04AtanP3_exact : (q11EdgeS002G023082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G023082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G023082F04AtanP3 = N3.frac (581031464374805564477437802122442028346508653503103834278287649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e86f2344e459116
  have hBridge2 : q11EdgeS002G023082F04AtanP2 = N3.frac (696305406792492170495852193435272992222401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79b1e30200741f60
  have hBridge3 : q11EdgeS002G023082F04AtanDown = N3.frac (28886833743) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28886833743 : Int) * (28886833743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (834449163695723390049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F04AtanDown ^ 2) = (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) := pow_two q11EdgeS002G023082F04AtanDown
  have hBridge10 : (q11EdgeS002G023082F04AtanDown ^ 2) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (696305406792492170495852193435272992222401 : Int) * (834449163695723390049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (581031464374805564477437802122442028346508653503103834278287649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F04AtanP2 * (q11EdgeS002G023082F04AtanDown ^ 2)) = N3.frac (581031464374805564477437802122442028346508653503103834278287649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (581031464374805564477437802122442028346508653503103834278287649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (581031464374805564477437802122442028346508653503103834278287649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F04AtanP2 * (q11EdgeS002G023082F04AtanDown ^ 2)) = q11EdgeS002G023082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F04AtanDown ^ 2) 2 q11EdgeS002G023082F04AtanP2 q11EdgeS002G023082F04AtanP3 q11EdgeS002G023082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_95a97e765d4389a9 : q11EdgeS002G023082F04AtanP4 = N3.frac (484841219528458001685915006029103452935935435231630766884101536909028361437046204801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G023082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F04AtanP4_exact : (q11EdgeS002G023082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G023082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G023082F04AtanP4 = N3.frac (484841219528458001685915006029103452935935435231630766884101536909028361437046204801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_95a97e765d4389a9
  have hBridge2 : q11EdgeS002G023082F04AtanP3 = N3.frac (581031464374805564477437802122442028346508653503103834278287649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e86f2344e459116
  have hBridge3 : q11EdgeS002G023082F04AtanDown = N3.frac (28886833743) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28886833743 : Int) * (28886833743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (834449163695723390049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F04AtanDown ^ 2) = (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) := pow_two q11EdgeS002G023082F04AtanDown
  have hBridge10 : (q11EdgeS002G023082F04AtanDown ^ 2) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (581031464374805564477437802122442028346508653503103834278287649 : Int) * (834449163695723390049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (484841219528458001685915006029103452935935435231630766884101536909028361437046204801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F04AtanP3 * (q11EdgeS002G023082F04AtanDown ^ 2)) = N3.frac (484841219528458001685915006029103452935935435231630766884101536909028361437046204801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (484841219528458001685915006029103452935935435231630766884101536909028361437046204801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (484841219528458001685915006029103452935935435231630766884101536909028361437046204801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F04AtanP3 * (q11EdgeS002G023082F04AtanDown ^ 2)) = q11EdgeS002G023082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F04AtanDown ^ 2) 3 q11EdgeS002G023082F04AtanP3 q11EdgeS002G023082F04AtanP4 q11EdgeS002G023082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b1e1c511195b4213 : q11EdgeS002G023082F04AtanP5 = N3.frac (404575350160736411073294587832570275271849344783795527565823074172009089284284991322190478464201259425249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G023082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F04AtanP5_exact : (q11EdgeS002G023082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G023082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G023082F04AtanP5 = N3.frac (404575350160736411073294587832570275271849344783795527565823074172009089284284991322190478464201259425249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1e1c511195b4213
  have hBridge2 : q11EdgeS002G023082F04AtanP4 = N3.frac (484841219528458001685915006029103452935935435231630766884101536909028361437046204801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_95a97e765d4389a9
  have hBridge3 : q11EdgeS002G023082F04AtanDown = N3.frac (28886833743) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28886833743 : Int) * (28886833743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (834449163695723390049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F04AtanDown ^ 2) = (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) := pow_two q11EdgeS002G023082F04AtanDown
  have hBridge10 : (q11EdgeS002G023082F04AtanDown ^ 2) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (484841219528458001685915006029103452935935435231630766884101536909028361437046204801 : Int) * (834449163695723390049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (404575350160736411073294587832570275271849344783795527565823074172009089284284991322190478464201259425249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F04AtanP4 * (q11EdgeS002G023082F04AtanDown ^ 2)) = N3.frac (404575350160736411073294587832570275271849344783795527565823074172009089284284991322190478464201259425249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (404575350160736411073294587832570275271849344783795527565823074172009089284284991322190478464201259425249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (404575350160736411073294587832570275271849344783795527565823074172009089284284991322190478464201259425249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F04AtanP4 * (q11EdgeS002G023082F04AtanDown ^ 2)) = q11EdgeS002G023082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F04AtanDown ^ 2) 4 q11EdgeS002G023082F04AtanP4 q11EdgeS002G023082F04AtanP5 q11EdgeS002G023082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_47ebaac881d14118 : q11EdgeS002G023082F04AtanP6 = N3.frac (337597562593530947827823373435540383597394262346096735151026151048258760735560817404367981344747172868568316410936547585947201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G023082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F04AtanP6_exact : (q11EdgeS002G023082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G023082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G023082F04AtanP6 = N3.frac (337597562593530947827823373435540383597394262346096735151026151048258760735560817404367981344747172868568316410936547585947201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_47ebaac881d14118
  have hBridge2 : q11EdgeS002G023082F04AtanP5 = N3.frac (404575350160736411073294587832570275271849344783795527565823074172009089284284991322190478464201259425249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1e1c511195b4213
  have hBridge3 : q11EdgeS002G023082F04AtanDown = N3.frac (28886833743) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28886833743 : Int) * (28886833743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (834449163695723390049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F04AtanDown ^ 2) = (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanDown) := pow_two q11EdgeS002G023082F04AtanDown
  have hBridge10 : (q11EdgeS002G023082F04AtanDown ^ 2) = N3.frac (834449163695723390049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (404575350160736411073294587832570275271849344783795527565823074172009089284284991322190478464201259425249 : Int) * (834449163695723390049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (337597562593530947827823373435540383597394262346096735151026151048258760735560817404367981344747172868568316410936547585947201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F04AtanP5 * (q11EdgeS002G023082F04AtanDown ^ 2)) = N3.frac (337597562593530947827823373435540383597394262346096735151026151048258760735560817404367981344747172868568316410936547585947201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (337597562593530947827823373435540383597394262346096735151026151048258760735560817404367981344747172868568316410936547585947201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (337597562593530947827823373435540383597394262346096735151026151048258760735560817404367981344747172868568316410936547585947201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F04AtanP5 * (q11EdgeS002G023082F04AtanDown ^ 2)) = q11EdgeS002G023082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F04AtanDown ^ 2) 5 q11EdgeS002G023082F04AtanP5 q11EdgeS002G023082F04AtanP6 q11EdgeS002G023082F04AtanP5_exact hBridge19
def q11EdgeS002G023082F04AtanSeries : QI := ⟨((451234243061302872820088819325705007498472408784318735553854933955599234872441246696424927828648494454365241026413759648733758710939921989738732073437984477553 : Rat) / (5005 * 2 ^ 520)), ((451234243076927224321929496434034552204052412543651899754915201240047958020609385493523571870429375024771390524974336043744581135413748846132571836212633382543 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G023082F04AtanShifted : QI := ⟨((451234243061302872820088819325705007498472408784318735553854933955599234872441246696424927828648494454365241026413759648733758710939921989738732073437984477553 : Rat) / (5005 * 2 ^ 520)), ((451234243076927224321929496434034552204052412543651899754915201240047958020609385493523571870429375024771390524974336043744581135413748846132571836212633382543 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G023082F04AtanPositive : QI := ⟨((506090567133012549653659375617598575070478434478170545632771715796937371208356841895666130395083335070084452905126103377552676451111510970053777274103308224697327999391656173 : Rat) / (95462799072265625 * 2 ^ 520)), ((506090567133310560510053885082448310306918922101534786218711963837661016076887427429383433730731758301640194730274438386444053757491968487536216861460278123125192694539982611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G023082F04AtanValue : QI := ⟨((26534822437 : Rat) / 17179869184), ((849114317985 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f3f318d5f6f91c37 : q11EdgeS002G023082F04AtanSeries.lo = N3.frac (451234243061302872820088819325705007498472408784318735553854933955599234872441246696424927828648494454365241026413759648733758710939921989738732073437984477553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74abe42a81c7da17 : q11EdgeS002G023082F04AtanSeries.hi = N3.frac (451234243076927224321929496434034552204052412543651899754915201240047958020609385493523571870429375024771390524974336043744581135413748846132571836212633382543) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F04AtanSeries_exact : atser q11EdgeS002G023082F04AtanRatio = q11EdgeS002G023082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G023082F04AtanRatio q11EdgeS002G023082F04AtanDown q11EdgeS002G023082F04AtanUp q11EdgeS002G023082F04AtanH0 q11EdgeS002G023082F04AtanP6 q11EdgeS002G023082F04AtanSeries
    q11EdgeS002G023082F04AtanDown_exact q11EdgeS002G023082F04AtanUp_exact q11EdgeS002G023082F04AtanH0_exact q11EdgeS002G023082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F04AtanDown = N3.frac (28886833743) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G023082F04AtanUp = N3.frac (1805427109) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G023082F04AtanH0 = N3.frac (993937559930738091885185519345876642795431717909886036737932355262617110623548182923645679452077313727562835144587824523837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_02278ac9daa93f46
  have hBridge7 : q11EdgeS002G023082F04AtanP6 = N3.frac (337597562593530947827823373435540383597394262346096735151026151048258760735560817404367981344747172868568316410936547585947201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_47ebaac881d14118
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (28886833743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28886833743 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G023082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (28886833743 : Int) * (993937559930738091885185519345876642795431717909886036737932355262617110623548182923645679452077313727562835144587824523837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (28711709044642329855564411542055448693018634795171753399325842008051631577649475420865104405772428697630159215407425853282137559431891 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanH0) = N3.frac (28711709044642329855564411542055448693018634795171753399325842008051631577649475420865104405772428697630159215407425853282137559431891) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28886833743 : Int) * (337597562593530947827823373435540383597394262346096735151026151048258760735560817404367981344747172868568316410936547585947201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9752124662681364377227540778001857788340372304413821513302796421176255991011361720225158679098237149023613346600142517037664798463203343 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanP6) = N3.frac (9752124662681364377227540778001857788340372304413821513302796421176255991011361720225158679098237149023613346600142517037664798463203343) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9752124662681364377227540778001857788340372304413821513302796421176255991011361720225158679098237149023613346600142517037664798463203343 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (9752124662681364377227540778001857788340372304413821513302796421176255991011361720225158679098237149023613346600142517037664798463203343 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanP6) / (13 : Rat)) = N3.frac (9752124662681364377227540778001857788340372304413821513302796421176255991011361720225158679098237149023613346600142517037664798463203343) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((28711709044642329855564411542055448693018634795171753399325842008051631577649475420865104405772428697630159215407425853282137559431891 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (9752124662681364377227540778001857788340372304413821513302796421176255991011361720225158679098237149023613346600142517037664798463203343 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (451234243061302872820088819325705007498472408784318735553854933955599234872441246696424927828648494454365241026413759648733758710939921989738732073437984477553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanH0) - ((q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanP6) / (13 : Rat))) = N3.frac (451234243061302872820088819325705007498472408784318735553854933955599234872441246696424927828648494454365241026413759648733758710939921989738732073437984477553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((28711709044642329855564411542055448693018634795171753399325842008051631577649475420865104405772428697630159215407425853282137559431891 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (9752124662681364377227540778001857788340372304413821513302796421176255991011361720225158679098237149023613346600142517037664798463203343 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (451234243061302872827597955315969658068937615183380166050877020629997877437684399940730644941727242978938613209319402253481940987822031727857733968254651051663 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanH0) + ((q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanP6) / (13 : Rat))) = N3.frac (451234243061302872827597955315969658068937615183380166050877020629997877437684399940730644941727242978938613209319402253481940987822031727857733968254651051663) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1805427109 : Int) * 1099511627776 - (28886833743 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G023082F04AtanUp - q11EdgeS002G023082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((451234243061302872827597955315969658068937615183380166050877020629997877437684399940730644941727242978938613209319402253481940987822031727857733968254651051663 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (451234243076927224321929496434034552204052412543651899754915201240047958020609385493523571870429375024771390524974336043744581135413748846132571836212633382543 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanH0) + ((q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G023082F04AtanUp - q11EdgeS002G023082F04AtanDown)) = N3.frac (451234243076927224321929496434034552204052412543651899754915201240047958020609385493523571870429375024771390524974336043744581135413748846132571836212633382543) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G023082F04AtanSeries.lo = N3.frac (451234243061302872820088819325705007498472408784318735553854933955599234872441246696424927828648494454365241026413759648733758710939921989738732073437984477553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3f318d5f6f91c37
  have hBridge52 : q11EdgeS002G023082F04AtanSeries.hi = N3.frac (451234243076927224321929496434034552204052412543651899754915201240047958020609385493523571870429375024771390524974336043744581135413748846132571836212633382543) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74abe42a81c7da17
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (451234243061302872820088819325705007498472408784318735553854933955599234872441246696424927828648494454365241026413759648733758710939921989738732073437984477553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (451234243061302872820088819325705007498472408784318735553854933955599234872441246696424927828648494454365241026413759648733758710939921989738732073437984477553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanH0) - ((q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanP6) / (13 : Rat))) = q11EdgeS002G023082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (451234243076927224321929496434034552204052412543651899754915201240047958020609385493523571870429375024771390524974336043744581135413748846132571836212633382543 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (451234243076927224321929496434034552204052412543651899754915201240047958020609385493523571870429375024771390524974336043744581135413748846132571836212633382543 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanH0) + ((q11EdgeS002G023082F04AtanDown * q11EdgeS002G023082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G023082F04AtanUp - q11EdgeS002G023082F04AtanDown)) = q11EdgeS002G023082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8f111eeeef57670d : q11EdgeS002G023082F04AtanShifted.lo = N3.frac (451234243061302872820088819325705007498472408784318735553854933955599234872441246696424927828648494454365241026413759648733758710939921989738732073437984477553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d01aa54a4010d2e : q11EdgeS002G023082F04AtanShifted.hi = N3.frac (451234243076927224321929496434034552204052412543651899754915201240047958020609385493523571870429375024771390524974336043744581135413748846132571836212633382543) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F04AtanShifted_exact : atanS q11EdgeS002G023082F04AtanReduced = q11EdgeS002G023082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G023082F04AtanReduced q11EdgeS002G023082F04AtanRatio q11EdgeS002G023082F04AtanIndex q11EdgeS002G023082F04AtanSeries q11EdgeS002G023082F04AtanShifted
    q11EdgeS002G023082F04AtanIndex_exact q11EdgeS002G023082F04AtanRatio_exact q11EdgeS002G023082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F04AtanSeries.lo = N3.frac (451234243061302872820088819325705007498472408784318735553854933955599234872441246696424927828648494454365241026413759648733758710939921989738732073437984477553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3f318d5f6f91c37
  have hBridge5 : q11EdgeS002G023082F04AtanSeries.hi = N3.frac (451234243076927224321929496434034552204052412543651899754915201240047958020609385493523571870429375024771390524974336043744581135413748846132571836212633382543) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74abe42a81c7da17
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (451234243061302872820088819325705007498472408784318735553854933955599234872441246696424927828648494454365241026413759648733758710939921989738732073437984477553 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (451234243061302872820088819325705007498472408784318735553854933955599234872441246696424927828648494454365241026413759648733758710939921989738732073437984477553 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G023082F04AtanSeries.lo) = N3.frac (451234243061302872820088819325705007498472408784318735553854933955599234872441246696424927828648494454365241026413759648733758710939921989738732073437984477553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (451234243076927224321929496434034552204052412543651899754915201240047958020609385493523571870429375024771390524974336043744581135413748846132571836212633382543 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (451234243076927224321929496434034552204052412543651899754915201240047958020609385493523571870429375024771390524974336043744581135413748846132571836212633382543 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G023082F04AtanSeries.hi) = N3.frac (451234243076927224321929496434034552204052412543651899754915201240047958020609385493523571870429375024771390524974336043744581135413748846132571836212633382543) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G023082F04AtanShifted.lo = N3.frac (451234243061302872820088819325705007498472408784318735553854933955599234872441246696424927828648494454365241026413759648733758710939921989738732073437984477553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f111eeeef57670d
  have hBridge17 : q11EdgeS002G023082F04AtanShifted.hi = N3.frac (451234243076927224321929496434034552204052412543651899754915201240047958020609385493523571870429375024771390524974336043744581135413748846132571836212633382543) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d01aa54a4010d2e
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (451234243061302872820088819325705007498472408784318735553854933955599234872441246696424927828648494454365241026413759648733758710939921989738732073437984477553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (451234243061302872820088819325705007498472408784318735553854933955599234872441246696424927828648494454365241026413759648733758710939921989738732073437984477553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G023082F04AtanSeries.lo) = q11EdgeS002G023082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (451234243076927224321929496434034552204052412543651899754915201240047958020609385493523571870429375024771390524974336043744581135413748846132571836212633382543 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (451234243076927224321929496434034552204052412543651899754915201240047958020609385493523571870429375024771390524974336043744581135413748846132571836212633382543 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G023082F04AtanSeries.hi) = q11EdgeS002G023082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G023082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_758bca9fc49c8f3a : q11EdgeS002G023082F04AtanPositive.lo = N3.frac (506090567133012549653659375617598575070478434478170545632771715796937371208356841895666130395083335070084452905126103377552676451111510970053777274103308224697327999391656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e33257d1b346cfb9 : q11EdgeS002G023082F04AtanPositive.hi = N3.frac (506090567133310560510053885082448310306918922101534786218711963837661016076887427429383433730731758301640194730274438386444053757491968487536216861460278123125192694539982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F04AtanPositive_exact : atanP q11EdgeS002G023082F04AtanMagnitude = q11EdgeS002G023082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G023082F04AtanMagnitude q11EdgeS002G023082F04AtanReduced q11EdgeS002G023082F04AtanShifted q11EdgeS002G023082F04AtanPositive
    q11EdgeS002G023082F04AtanReduced_exact q11EdgeS002G023082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F04AtanMagnitude = N3.frac (34669634425703073280709) (910855274550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt7 : (1 : Int) * 910855274550000000000 < (34669634425703073280709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33758779151153073280708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G023082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G023082F04AtanShifted.lo = N3.frac (451234243061302872820088819325705007498472408784318735553854933955599234872441246696424927828648494454365241026413759648733758710939921989738732073437984477553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f111eeeef57670d
  have hBridge24 : q11EdgeS002G023082F04AtanShifted.hi = N3.frac (451234243076927224321929496434034552204052412543651899754915201240047958020609385493523571870429375024771390524974336043744581135413748846132571836212633382543) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d01aa54a4010d2e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (451234243076927224321929496434034552204052412543651899754915201240047958020609385493523571870429375024771390524974336043744581135413748846132571836212633382543 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506090567133012549653659375617598575070478434478170545632771715796937371208356841895666130395083335070084452905126103377552676451111510970053777274103308224697327999391656173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082F04AtanShifted.hi) = N3.frac (506090567133012549653659375617598575070478434478170545632771715796937371208356841895666130395083335070084452905126103377552676451111510970053777274103308224697327999391656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (451234243061302872820088819325705007498472408784318735553854933955599234872441246696424927828648494454365241026413759648733758710939921989738732073437984477553 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506090567133310560510053885082448310306918922101534786218711963837661016076887427429383433730731758301640194730274438386444053757491968487536216861460278123125192694539982611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082F04AtanShifted.lo) = N3.frac (506090567133310560510053885082448310306918922101534786218711963837661016076887427429383433730731758301640194730274438386444053757491968487536216861460278123125192694539982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G023082F04AtanPositive.lo = N3.frac (506090567133012549653659375617598575070478434478170545632771715796937371208356841895666130395083335070084452905126103377552676451111510970053777274103308224697327999391656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_758bca9fc49c8f3a
  have hBridge46 : q11EdgeS002G023082F04AtanPositive.hi = N3.frac (506090567133310560510053885082448310306918922101534786218711963837661016076887427429383433730731758301640194730274438386444053757491968487536216861460278123125192694539982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e33257d1b346cfb9
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (506090567133012549653659375617598575070478434478170545632771715796937371208356841895666130395083335070084452905126103377552676451111510970053777274103308224697327999391656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506090567133012549653659375617598575070478434478170545632771715796937371208356841895666130395083335070084452905126103377552676451111510970053777274103308224697327999391656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082F04AtanShifted.hi) = q11EdgeS002G023082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (506090567133310560510053885082448310306918922101534786218711963837661016076887427429383433730731758301640194730274438386444053757491968487536216861460278123125192694539982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506090567133310560510053885082448310306918922101534786218711963837661016076887427429383433730731758301640194730274438386444053757491968487536216861460278123125192694539982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082F04AtanShifted.lo) = q11EdgeS002G023082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G023082F04AtanValue_exact : atanI q11EdgeS002G023082F04AtanArgument = q11EdgeS002G023082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G023082F04AtanArgument q11EdgeS002G023082F04AtanMagnitude q11EdgeS002G023082F04AtanPositive q11EdgeS002G023082F04AtanValue
    q11EdgeS002G023082F04AtanMagnitude_exact q11EdgeS002G023082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F04AtanArgument = N3.frac (34669634425703073280709) (910855274550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt7 : (0 : Int) * 910855274550000000000 ≤ (34669634425703073280709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34669634425703073280709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G023082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082F04AtanPositive.lo = N3.frac (506090567133012549653659375617598575070478434478170545632771715796937371208356841895666130395083335070084452905126103377552676451111510970053777274103308224697327999391656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_758bca9fc49c8f3a
  have hBridge10 : q11EdgeS002G023082F04AtanPositive.hi = N3.frac (506090567133310560510053885082448310306918922101534786218711963837661016076887427429383433730731758301640194730274438386444053757491968487536216861460278123125192694539982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e33257d1b346cfb9
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1698228635968 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (506090567133012549653659375617598575070478434478170545632771715796937371208356841895666130395083335070084452905126103377552676451111510970053777274103308224697327999391656173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1107430287623829011861558853240745546297787257974112445572487536924509945371022898788634883218080062764387053974085744544679368963667068869802127183476728901416527748661248 rfl
  have hInt13 : (506090567133012549653659375617598575070478434478170545632771715796937371208356841895666130395083335070084452905126103377552676451111510970053777274103308224697327999391656173 : Int) * 1099511627776 < ((1698228635968 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 326558969562779972176458729799201929590588081550936672981704978409498483074736900045026701358604926068039370027194677363477968011279460775768383484513060871098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G023082F04AtanPositive.lo) = N3.frac (1698228635968) 1099511627776 := root129_rdn_cert (1698228635968 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1698228635970 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (506090567133310560510053885082448310306918922101534786218711963837661016076887427429383433730731758301640194730274438386444053757491968487536216861460278123125192694539982611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1107432246466907949512315262102849325809694446309469747544527960315134345173022750925614417022936980011628255131017945485147791453667414675339114941833407319828135344603135 rfl
  have hInt17 : (506090567133310560510053885082448310306918922101534786218711963837661016076887427429383433730731758301640194730274438386444053757491968487536216861460278123125192694539982611 : Int) * 1099511627776 ≤ (1698228635970 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 326558967603936893238807973390339825811076174362601315679732937986107858674934900192889721824800069150792128826037745162537499588789460429962846496754704192680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G023082F04AtanPositive.hi) = N3.frac (1698228635970) 1099511627776 := root129_rup_cert (1698228635970 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G023082F04AtanValue.lo = N3.frac (26534822437) (17179869184) := rfl
  have hBridge20 : q11EdgeS002G023082F04AtanValue.hi = N3.frac (849114317985) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698228635968 : Int) * 17179869184 = (26534822437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G023082F04AtanPositive.lo) = q11EdgeS002G023082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698228635970 : Int) * 549755813888 = (849114317985 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G023082F04AtanPositive.hi) = q11EdgeS002G023082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G023082F04 : EV := ⟨⟨((1839150132351 : Rat) / 274877906944), ((28736720819 : Rat) / 4294967296)⟩, ⟨((4245132883591 : Rat) / 2199023255552), ((2122566441833 : Rat) / 1099511627776)⟩, ⟨((26534822437 : Rat) / 17179869184), ((849114317985 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G023082F04AtU_exact : edge q11EdgeS002G023082F04U q11EdgeS002G023082Y = q11EdgeS002G023082F04 := by
  refine q11Edge082_exact q11EdgeS002G023082F04U q11EdgeS002G023082Y q11EdgeS002G023082F04LogArgument q11EdgeS002G023082F04AtanArgument q11EdgeS002G023082F04LogValue q11EdgeS002G023082F04AtanValue q11EdgeS002G023082F04
    q11EdgeS002G023082F04LogArgument_exact q11EdgeS002G023082F04AtanArgument_exact q11EdgeS002G023082F04LogValue_exact q11EdgeS002G023082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F04U = N3.frac (34669634425703073280709) (5031641552646805205000) := rfl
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
  have hInt18 : (0 : Int) * 5031641552646805205000 ≤ (34669634425703073280709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34669634425703073280709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G023082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006328310529361041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006328310529361040 rfl
  have hInt22 : (0 : Int) * 1006328310529361041 ≤ (182171054910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182171054910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G023082F04LogValue.lo = N3.frac (4245132883591) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G023082F04LogValue.hi = N3.frac (2122566441833) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4245132883591 : Int) * (2199023255552 : Int) = (4245132883591 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F04LogValue.lo) = N3.frac (4245132883591) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2122566441833 : Int) * (1099511627776 : Int) = (2122566441833 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F04LogValue.hi) = N3.frac (2122566441833) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G023082F04AtanValue.lo = N3.frac (26534822437) (17179869184) := rfl
  have hBridge37 : q11EdgeS002G023082F04AtanValue.hi = N3.frac (849114317985) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4245132883591 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2046109628039 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F04LogValue.lo) - (1 : Rat)) = N3.frac (2046109628039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34669634425703073280709 : Int) * (2046109628039 : Int) * (11064696787872097584311078748160000 : Int) = (70937872799023424651450651424199651 : Int) * 5031641552646805205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F04LogValue.lo) - (1 : Rat))) = N3.frac (70937872799023424651450651424199651) (11064696787872097584311078748160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (135067099461329316214734848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (182171054910000000 : Int) * (26534822437 : Int) * (135067099461329316214734848 : Int) = (37764660899983023559921875 : Int) * 1006328310529361041 * 17179869184 := rfl
  have hBridge52 : (q11EdgeS002G023082Y * q11EdgeS002G023082F04AtanValue.lo) = N3.frac (37764660899983023559921875) (135067099461329316214734848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (135067099461329316214734848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70937872799023424651450651424199651 : Int) * 135067099461329316214734848 + (37764660899983023559921875 : Int) * 11064696787872097584311078748160000) * (11064696787872097584311078748160000 : Int) = (74031553819950033941479451424199651 : Int) * 11064696787872097584311078748160000 * 135067099461329316214734848 := rfl
  have hBridge57 : ((q11EdgeS002G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F04AtanValue.lo)) = N3.frac (74031553819950033941479451424199651) (11064696787872097584311078748160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2122566441833 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1023054814057 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F04LogValue.hi) - (1 : Rat)) = N3.frac (1023054814057) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34669634425703073280709 : Int) * (1023054814057 : Int) * (5532348393936048792155539374080000 : Int) = (35468936400811823616689190960126413 : Int) * 5031641552646805205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F04LogValue.hi) - (1 : Rat))) = N3.frac (35468936400811823616689190960126413) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4322147182762538118871515136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (182171054910000000 : Int) * (849114317985 : Int) * (4322147182762538118871515136 : Int) = (1208469148800879965283984375 : Int) * 1006328310529361041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G023082Y * q11EdgeS002G023082F04AtanValue.hi) = N3.frac (1208469148800879965283984375) (4322147182762538118871515136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4322147182762538118871515136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((35468936400811823616689190960126413 : Int) * 4322147182762538118871515136 + (1208469148800879965283984375 : Int) * 5532348393936048792155539374080000) * (5532348393936048792155539374080000 : Int) = (37015776911276949972252690960126413 : Int) * 5532348393936048792155539374080000 * 4322147182762538118871515136 := rfl
  have hBridge77 : ((q11EdgeS002G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F04AtanValue.hi)) = N3.frac (37015776911276949972252690960126413) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11064696787872097584311078748160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7356600529404 : Int) * 11064696787872097584311078748160000 ≤ (74031553819950033941479451424199651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5201266599689317741090158124466176 rfl
  have hInt80 : (74031553819950033941479451424199651 : Int) * 1099511627776 < ((7356600529404 : Int)+1) * 11064696787872097584311078748160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5863430188182779843220920623693823 rfl
  have hBridge81 : (rdn ((q11EdgeS002G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F04AtanValue.lo))) = N3.frac (7356600529404) 1099511627776 := root129_rdn_cert (7356600529404 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5532348393936048792155539374080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7356600529664 : Int)-1) * 5532348393936048792155539374080000 < (37015776911276949972252690960126413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1212873019221912328493175027007487 rfl
  have hInt84 : (37015776911276949972252690960126413 : Int) * 1099511627776 ≤ (7356600529664 : Int) * 5532348393936048792155539374080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4319475374714136463662364347072512 rfl
  have hBridge85 : (rup ((q11EdgeS002G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F04AtanValue.hi))) = N3.frac (7356600529664) 1099511627776 := root129_rup_cert (7356600529664 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G023082F04.g.lo = N3.frac (1839150132351) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7356600529404 : Int) * 274877906944 = (1839150132351 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F04AtanValue.lo))) = q11EdgeS002G023082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G023082F04.g.hi = N3.frac (28736720819) (4294967296) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7356600529664 : Int) * 4294967296 = (28736720819 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F04AtanValue.hi))) = q11EdgeS002G023082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G023082F04.l.lo = N3.frac (4245132883591) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4245132883591 : Int) * 2199023255552 = (4245132883591 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F04LogValue.lo) = q11EdgeS002G023082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G023082F04.l.hi = N3.frac (2122566441833) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2122566441833 : Int) * 1099511627776 = (2122566441833 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F04LogValue.hi) = q11EdgeS002G023082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G023082F04.a.lo = N3.frac (26534822437) (17179869184) := rfl
  have hInt107 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (26534822437 : Int) * 17179869184 = (26534822437 : Int) * 17179869184 := rfl
  have hBridge110 : q11EdgeS002G023082F04AtanValue.lo = q11EdgeS002G023082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G023082F04.a.hi = N3.frac (849114317985) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (849114317985 : Int) * 549755813888 = (849114317985 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G023082F04AtanValue.hi = q11EdgeS002G023082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G023082F04_exact : edge (q11EdgeS002G023082X + frequencyEdge 4) q11EdgeS002G023082Y = q11EdgeS002G023082F04 := by
  rw [q11EdgeS002G023082F04U_exact]
  exact q11EdgeS002G023082F04AtU_exact

end Li2Lean.P0.Q11Data
end
