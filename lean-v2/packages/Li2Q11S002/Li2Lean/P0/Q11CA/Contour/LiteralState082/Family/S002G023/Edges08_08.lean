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
def q11EdgeS002G023082P08U : Rat := ((5737695497983943351959 : Rat) / 5031641552646805205000)
def q11EdgeS002G023082P08LogArgument : Rat := ((33750806958760767567347125377110312549137681 : Rat) / 25317416714321952595474113293215092025000000)
def q11EdgeS002G023082P08AtanArgument : Rat := ((5737695497983943351959 : Rat) / 910855274550000000000)
theorem q11EdgeS002G023082P08U_exact : q11EdgeS002G023082X - pinnedEdge 8 = q11EdgeS002G023082P08U := by
  have hBridge1 : q11EdgeS002G023082X = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027247438792449858209 : Int) * 32 - (40 : Int) * 5031641552646805205000) * (5031641552646805205000 : Int) = (5737695497983943351959 : Int) * 5031641552646805205000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G023082X - pinnedEdge 8) = N3.frac (5737695497983943351959) (5031641552646805205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G023082P08U = N3.frac (5737695497983943351959) (5031641552646805205000) := rfl
  have hInt9 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5737695497983943351959 : Int) * 5031641552646805205000 = (5737695497983943351959 : Int) * 5031641552646805205000 := rfl
  have hBridge12 : (q11EdgeS002G023082X - pinnedEdge 8) = q11EdgeS002G023082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G023082P08LogArgument_exact : q11EdgeS002G023082P08U ^ 2 + q11EdgeS002G023082Y ^ 2 = q11EdgeS002G023082P08LogArgument := by
  have hBridge1 : q11EdgeS002G023082P08U = N3.frac (5737695497983943351959) (5031641552646805205000) := rfl
  have hInt2 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5737695497983943351959 : Int) * (5737695497983943351959 : Int) * (25317416714321952595474113293215092025000000 : Int) = (32921149627585211689644625377110312549137681 : Int) * 5031641552646805205000 * 5031641552646805205000 := rfl
  have hBridge6 : (q11EdgeS002G023082P08U * q11EdgeS002G023082P08U) = N3.frac (32921149627585211689644625377110312549137681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P08U ^ 2) = (q11EdgeS002G023082P08U * q11EdgeS002G023082P08U) := pow_two q11EdgeS002G023082P08U
  have hBridge8 : (q11EdgeS002G023082P08U ^ 2) = N3.frac (32921149627585211689644625377110312549137681) (25317416714321952595474113293215092025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((32921149627585211689644625377110312549137681 : Int) * 1012696668572878103818964531728603681 + (33186293247022235108100000000000000 : Int) * 25317416714321952595474113293215092025000000) * (25317416714321952595474113293215092025000000 : Int) = (33750806958760767567347125377110312549137681 : Int) * 25317416714321952595474113293215092025000000 * 1012696668572878103818964531728603681 := rfl
  have hBridge21 : ((q11EdgeS002G023082P08U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = N3.frac (33750806958760767567347125377110312549137681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G023082P08LogArgument = N3.frac (33750806958760767567347125377110312549137681) (25317416714321952595474113293215092025000000) := rfl
  have hInt23 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33750806958760767567347125377110312549137681 : Int) * 25317416714321952595474113293215092025000000 = (33750806958760767567347125377110312549137681 : Int) * 25317416714321952595474113293215092025000000 := rfl
  have hBridge26 : ((q11EdgeS002G023082P08U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = q11EdgeS002G023082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G023082P08AtanArgument_exact : q11EdgeS002G023082P08U / q11EdgeS002G023082Y = q11EdgeS002G023082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G023082P08U = N3.frac (5737695497983943351959) (5031641552646805205000) := rfl
  have hBridge2 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (182171054910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5737695497983943351959 : Int) * 1006328310529361041 * (910855274550000000000 : Int) = (5737695497983943351959 : Int) * 5031641552646805205000 * (182171054910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G023082P08U / q11EdgeS002G023082Y) = N3.frac (5737695497983943351959) (910855274550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G023082P08AtanArgument = N3.frac (5737695497983943351959) (910855274550000000000) := rfl
  have hInt10 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5737695497983943351959 : Int) * 910855274550000000000 = (5737695497983943351959 : Int) * 910855274550000000000 := rfl
  have hBridge13 : (q11EdgeS002G023082P08U / q11EdgeS002G023082Y) = q11EdgeS002G023082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G023082P08LogK : Int := 0
def q11EdgeS002G023082P08LogDown : Rat := ((732882922391 : Rat) / 549755813888)
def q11EdgeS002G023082P08LogUp : Rat := ((1465765844783 : Rat) / 1099511627776)
def q11EdgeS002G023082P08LogY : Rat := ((183127108503 : Rat) / 1282638736279)
theorem q11EdgeS002G023082P08LogK_exact : logRed q11EdgeS002G023082P08LogArgument = q11EdgeS002G023082P08LogK := by
  have hBridge1 : q11EdgeS002G023082P08LogArgument = N3.frac (33750806958760767567347125377110312549137681) (25317416714321952595474113293215092025000000) := rfl
  have hInt2 : (25317416714321952595474113293215092025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2460345697718224832928415381743836302227279 : Int) * 33750806958760767567347125377110312549137681 + (3279902275674546752469270834476661762792445 : Int) * 25317416714321952595474113293215092025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G023082P08LogArgument.num = (33750806958760767567347125377110312549137681 : Int) ∧ q11EdgeS002G023082P08LogArgument.den = (25317416714321952595474113293215092025000000 : Nat) := N3.canonical hInt2 (-2460345697718224832928415381743836302227279) (3279902275674546752469270834476661762792445) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33750806958760767567347125377110312549137681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33750806958760767567347125377110312549137681 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33750806958760767567347125377110312549137681 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25317416714321952595474113293215092025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25317416714321952595474113293215092025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25317416714321952595474113293215092025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33750806958760767567347125377110312549137681 : Int) * 1 * (25317416714321952595474113293215092025000000 : Int) = (33750806958760767567347125377110312549137681 : Int) * 25317416714321952595474113293215092025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G023082P08LogArgument / pow2z (0 : Int)) = N3.frac (33750806958760767567347125377110312549137681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25317416714321952595474113293215092025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25317416714321952595474113293215092024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (33750806958760767567347125377110312549137681 : Int) * 3 ≤ (4 : Int) * 25317416714321952595474113293215092025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17245981005507679855077041529430452586957 rfl
  have hBridge42 : (q11EdgeS002G023082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25317416714321952595474113293215092025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25317416714321952595474113293215092024999999 rfl
  have hInt45 : (2 : Int) * 25317416714321952595474113293215092025000000 ≤ (33750806958760767567347125377110312549137681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50617587447638397511093149544900753597413043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G023082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G023082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G023082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33750806958760767567347125377110312549137681 : Int) - (Nat.log2 25317416714321952595474113293215092025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G023082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS002G023082P08LogDown_exact : rdn (q11EdgeS002G023082P08LogArgument / pow2z q11EdgeS002G023082P08LogK) = q11EdgeS002G023082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G023082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G023082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P08LogArgument = N3.frac (33750806958760767567347125377110312549137681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33750806958760767567347125377110312549137681 : Int) * 1 * (25317416714321952595474113293215092025000000 : Int) = (33750806958760767567347125377110312549137681 : Int) * 25317416714321952595474113293215092025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P08LogArgument / pow2z q11EdgeS002G023082P08LogK) = N3.frac (33750806958760767567347125377110312549137681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25317416714321952595474113293215092025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1465765844782 : Int) * 25317416714321952595474113293215092025000000 ≤ (33750806958760767567347125377110312549137681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14556047308154348379122171162495557897827456 rfl
  have hInt18 : (33750806958760767567347125377110312549137681 : Int) * 1099511627776 < ((1465765844782 : Int)+1) * 25317416714321952595474113293215092025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10761369406167604216351942130719534127172543 rfl
  have hBridge19 : (rdn (q11EdgeS002G023082P08LogArgument / pow2z q11EdgeS002G023082P08LogK)) = N3.frac (1465765844782) 1099511627776 := root129_rdn_cert (1465765844782 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082P08LogDown = N3.frac (732882922391) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465765844782 : Int) * 549755813888 = (732882922391 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G023082P08LogArgument / pow2z q11EdgeS002G023082P08LogK)) = q11EdgeS002G023082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082P08LogUp_exact : rup (q11EdgeS002G023082P08LogArgument / pow2z q11EdgeS002G023082P08LogK) = q11EdgeS002G023082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G023082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G023082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P08LogArgument = N3.frac (33750806958760767567347125377110312549137681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33750806958760767567347125377110312549137681 : Int) * 1 * (25317416714321952595474113293215092025000000 : Int) = (33750806958760767567347125377110312549137681 : Int) * 25317416714321952595474113293215092025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P08LogArgument / pow2z q11EdgeS002G023082P08LogK) = N3.frac (33750806958760767567347125377110312549137681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25317416714321952595474113293215092025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1465765844783 : Int)-1) * 25317416714321952595474113293215092025000000 < (33750806958760767567347125377110312549137681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14556047308154348379122171162495557897827455 rfl
  have hInt18 : (33750806958760767567347125377110312549137681 : Int) * 1099511627776 ≤ (1465765844783 : Int) * 25317416714321952595474113293215092025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10761369406167604216351942130719534127172544 rfl
  have hBridge19 : (rup (q11EdgeS002G023082P08LogArgument / pow2z q11EdgeS002G023082P08LogK)) = N3.frac (1465765844783) 1099511627776 := root129_rup_cert (1465765844783 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082P08LogUp = N3.frac (1465765844783) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465765844783 : Int) * 1099511627776 = (1465765844783 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G023082P08LogArgument / pow2z q11EdgeS002G023082P08LogK)) = q11EdgeS002G023082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082P08LogY_exact : logCoordinate q11EdgeS002G023082P08LogDown = q11EdgeS002G023082P08LogY := by
  have hBridge1 : q11EdgeS002G023082P08LogDown = N3.frac (732882922391) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732882922391 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (183127108503 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G023082P08LogDown - (1 : Rat)) = N3.frac (183127108503) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((732882922391 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1282638736279 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G023082P08LogDown + (1 : Rat)) = N3.frac (1282638736279) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (183127108503 : Int) * 549755813888 * (1282638736279 : Int) = (183127108503 : Int) * 549755813888 * (1282638736279 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G023082P08LogDown - (1 : Rat)) / (q11EdgeS002G023082P08LogDown + (1 : Rat))) = N3.frac (183127108503) (1282638736279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G023082P08LogDown = ((q11EdgeS002G023082P08LogDown - (1 : Rat)) / (q11EdgeS002G023082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G023082P08LogDown = N3.frac (183127108503) (1282638736279) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G023082P08LogY = N3.frac (183127108503) (1282638736279) := rfl
  have hInt23 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183127108503 : Int) * 1282638736279 = (183127108503 : Int) * 1282638736279 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G023082P08LogDown = q11EdgeS002G023082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G023082P08LogH0 : Rat := ((4671771337349246629127394554660391888042621656533246848843512347155913355876010719343492427060987350548043526801579380134092 : Rat) / 4639853264860835525254406039219229941735964611765969218290058894624168268172290987731013264731677955531019683571729513202385)
def q11EdgeS002G023082P08LogH1 : Rat := ((2855305850176668014765031360702870391113661245835976563584902493781126475589186189953593385952569569 : Rat) / 8460904587663839104351539783695338250513854828269671641152965211000064528894379223185208829467269955)
def q11EdgeS002G023082P08LogH2 : Rat := ((347932603044077848173701246773444354373230440944828791635710294081971959392 : Rat) / 1714300056850280257449470864114017631546313681842584797402914027520741553585)
def q11EdgeS002G023082P08LogH3 : Rat := ((30252037071162342333946832791113113453179277979415 : Rat) / 208404998860410513432196219685465248870967997670637)
def q11EdgeS002G023082P08LogH4 : Rat := ((18398603246655317032533332 : Rat) / 162871050652535620965818259)
def q11EdgeS002G023082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082P08LogP1 : Rat := ((33535537868669534901009 : Rat) / 1645162127803390110765841)
def q11EdgeS002G023082P08LogP2 : Rat := ((1124632300140968411477918178801293131429218081 : Rat) / 2706558426758578096522028827083964271051532437281)
def q11EdgeS002G023082P08LogP3 : Rat := ((37715149089706368477055938193120624583645969276038444462552607943729 : Rat) / 4452727420390338331037586660036409432587827745045674798449127344209718321)
def q11EdgeS002G023082P08LogP4 : Rat := ((1264797810520365257675387134308826728482557775867559455177282146947994997196831383057322561 : Rat) / 7325458517457869354416917561640985498280393790709672416582653862337718206834960366394120198672961)
def q11EdgeS002G023082P08LogP5 : Rat := ((42415674870916024160827675585749873862102582961393899303087803721211370429971381518048862091649988968651717364049 : Rat) / 12051566921716455909751703997972025822690817173418101865688464661361476021226729838262372116186176507872778398887609125201)
def q11EdgeS002G023082P08LogP6 : Rat := ((1422432470858779114769368125918005586147577188889733781542539925460184634638997183789199058840227708687359900614900550897068393630425441 : Rat) / 19826781480295996779528562356217885546955289988513962658676318890424134007883892445147529072004530621037850805085058369214023117041720622163059041)
theorem q11EdgeS002G023082P08LogH6_exact : hsum (q11EdgeS002G023082P08LogY ^ 2) 6 0 = q11EdgeS002G023082P08LogH6 := by
  have hBridge1 : q11EdgeS002G023082P08LogY = N3.frac (183127108503) (1282638736279) := rfl
  have hInt2 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183127108503 : Int) * (183127108503 : Int) * (1645162127803390110765841 : Int) = (33535537868669534901009 : Int) * 1282638736279 * 1282638736279 := rfl
  have hBridge6 : (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) = N3.frac (33535537868669534901009) (1645162127803390110765841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P08LogY ^ 2) = (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) := pow_two q11EdgeS002G023082P08LogY
  have hBridge8 : (q11EdgeS002G023082P08LogY ^ 2) = N3.frac (33535537868669534901009) (1645162127803390110765841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G023082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G023082P08LogH5_exact : hsum (q11EdgeS002G023082P08LogY ^ 2) 5 1 = q11EdgeS002G023082P08LogH5 := by
  have hBridge1 : q11EdgeS002G023082P08LogY = N3.frac (183127108503) (1282638736279) := rfl
  have hInt2 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183127108503 : Int) * (183127108503 : Int) * (1645162127803390110765841 : Int) = (33535537868669534901009 : Int) * 1282638736279 * 1282638736279 := rfl
  have hBridge6 : (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) = N3.frac (33535537868669534901009) (1645162127803390110765841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P08LogY ^ 2) = (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) := pow_two q11EdgeS002G023082P08LogY
  have hBridge8 : (q11EdgeS002G023082P08LogY ^ 2) = N3.frac (33535537868669534901009) (1645162127803390110765841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33535537868669534901009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1645162127803390110765841 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G023082P08LogY ^ 2) * q11EdgeS002G023082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082P08LogY ^ 2) * q11EdgeS002G023082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082P08LogY ^ 2) * q11EdgeS002G023082P08LogH6)) = q11EdgeS002G023082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P08LogY ^ 2) 5 0 q11EdgeS002G023082P08LogH6 q11EdgeS002G023082P08LogH5 q11EdgeS002G023082P08LogH6_exact hBridge32
theorem q11EdgeS002G023082P08LogH4_exact : hsum (q11EdgeS002G023082P08LogY ^ 2) 4 2 = q11EdgeS002G023082P08LogH4 := by
  have hBridge1 : q11EdgeS002G023082P08LogY = N3.frac (183127108503) (1282638736279) := rfl
  have hInt2 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183127108503 : Int) * (183127108503 : Int) * (1645162127803390110765841 : Int) = (33535537868669534901009 : Int) * 1282638736279 * 1282638736279 := rfl
  have hBridge6 : (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) = N3.frac (33535537868669534901009) (1645162127803390110765841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P08LogY ^ 2) = (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) := pow_two q11EdgeS002G023082P08LogY
  have hBridge8 : (q11EdgeS002G023082P08LogY ^ 2) = N3.frac (33535537868669534901009) (1645162127803390110765841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P08LogH4 = N3.frac (18398603246655317032533332) (162871050652535620965818259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18096783405837291218424251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33535537868669534901009 : Int) * (1 : Int) * (18096783405837291218424251 : Int) = (33535537868669534901009 : Int) * 1645162127803390110765841 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G023082P08LogY ^ 2) * q11EdgeS002G023082P08LogH5) = N3.frac (33535537868669534901009) (18096783405837291218424251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18096783405837291218424251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162871050652535620965818259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18096783405837291218424251 + (33535537868669534901009 : Int) * 9) * (162871050652535620965818259 : Int) = (18398603246655317032533332 : Int) * 9 * 18096783405837291218424251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082P08LogY ^ 2) * q11EdgeS002G023082P08LogH5)) = N3.frac (18398603246655317032533332) (162871050652535620965818259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162871050652535620965818259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162871050652535620965818259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18398603246655317032533332 : Int) * 162871050652535620965818259 = (18398603246655317032533332 : Int) * 162871050652535620965818259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082P08LogY ^ 2) * q11EdgeS002G023082P08LogH5)) = q11EdgeS002G023082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P08LogY ^ 2) 4 1 q11EdgeS002G023082P08LogH5 q11EdgeS002G023082P08LogH4 q11EdgeS002G023082P08LogH5_exact hBridge32
theorem q11EdgeS002G023082P08LogH3_exact : hsum (q11EdgeS002G023082P08LogY ^ 2) 3 3 = q11EdgeS002G023082P08LogH3 := by
  have hBridge1 : q11EdgeS002G023082P08LogY = N3.frac (183127108503) (1282638736279) := rfl
  have hInt2 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183127108503 : Int) * (183127108503 : Int) * (1645162127803390110765841 : Int) = (33535537868669534901009 : Int) * 1282638736279 * 1282638736279 := rfl
  have hBridge6 : (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) = N3.frac (33535537868669534901009) (1645162127803390110765841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P08LogY ^ 2) = (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) := pow_two q11EdgeS002G023082P08LogY
  have hBridge8 : (q11EdgeS002G023082P08LogY ^ 2) = N3.frac (33535537868669534901009) (1645162127803390110765841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P08LogH3 = N3.frac (30252037071162342333946832791113113453179277979415) (208404998860410513432196219685465248870967997670637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P08LogH4 = N3.frac (18398603246655317032533332) (162871050652535620965818259) := rfl
  have hInt19 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162871050652535620965818259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29772142694344359061742317097923606981566856810091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33535537868669534901009 : Int) * (18398603246655317032533332 : Int) * (29772142694344359061742317097923606981566856810091 : Int) = (68556339545426181743502241884215210230345881332 : Int) * 1645162127803390110765841 * 162871050652535620965818259 := rfl
  have hBridge23 : ((q11EdgeS002G023082P08LogY ^ 2) * q11EdgeS002G023082P08LogH4) = N3.frac (68556339545426181743502241884215210230345881332) (29772142694344359061742317097923606981566856810091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29772142694344359061742317097923606981566856810091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (208404998860410513432196219685465248870967997670637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29772142694344359061742317097923606981566856810091 + (68556339545426181743502241884215210230345881332 : Int) * 7) * (208404998860410513432196219685465248870967997670637 : Int) = (30252037071162342333946832791113113453179277979415 : Int) * 7 * 29772142694344359061742317097923606981566856810091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082P08LogY ^ 2) * q11EdgeS002G023082P08LogH4)) = N3.frac (30252037071162342333946832791113113453179277979415) (208404998860410513432196219685465248870967997670637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (208404998860410513432196219685465248870967997670637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (208404998860410513432196219685465248870967997670637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30252037071162342333946832791113113453179277979415 : Int) * 208404998860410513432196219685465248870967997670637 = (30252037071162342333946832791113113453179277979415 : Int) * 208404998860410513432196219685465248870967997670637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082P08LogY ^ 2) * q11EdgeS002G023082P08LogH4)) = q11EdgeS002G023082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P08LogY ^ 2) 3 2 q11EdgeS002G023082P08LogH4 q11EdgeS002G023082P08LogH3 q11EdgeS002G023082P08LogH4_exact hBridge32
theorem q11EdgeS002G023082P08LogH2_exact : hsum (q11EdgeS002G023082P08LogY ^ 2) 2 4 = q11EdgeS002G023082P08LogH2 := by
  have hBridge1 : q11EdgeS002G023082P08LogY = N3.frac (183127108503) (1282638736279) := rfl
  have hInt2 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183127108503 : Int) * (183127108503 : Int) * (1645162127803390110765841 : Int) = (33535537868669534901009 : Int) * 1282638736279 * 1282638736279 := rfl
  have hBridge6 : (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) = N3.frac (33535537868669534901009) (1645162127803390110765841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P08LogY ^ 2) = (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) := pow_two q11EdgeS002G023082P08LogY
  have hBridge8 : (q11EdgeS002G023082P08LogY ^ 2) = N3.frac (33535537868669534901009) (1645162127803390110765841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P08LogH2 = N3.frac (347932603044077848173701246773444354373230440944828791635710294081971959392) (1714300056850280257449470864114017631546313681842584797402914027520741553585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P08LogH3 = N3.frac (30252037071162342333946832791113113453179277979415) (208404998860410513432196219685465248870967997670637) := rfl
  have hInt19 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (208404998860410513432196219685465248870967997670637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (342860011370056051489894172822803526309262736368516959480582805504148310717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33535537868669534901009 : Int) * (30252037071162342333946832791113113453179277979415 : Int) * (342860011370056051489894172822803526309262736368516959480582805504148310717 : Int) = (1014518334804359336761414790128165612793540915262366431025497715564729735 : Int) * 1645162127803390110765841 * 208404998860410513432196219685465248870967997670637 := rfl
  have hBridge23 : ((q11EdgeS002G023082P08LogY ^ 2) * q11EdgeS002G023082P08LogH3) = N3.frac (1014518334804359336761414790128165612793540915262366431025497715564729735) (342860011370056051489894172822803526309262736368516959480582805504148310717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (342860011370056051489894172822803526309262736368516959480582805504148310717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1714300056850280257449470864114017631546313681842584797402914027520741553585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 342860011370056051489894172822803526309262736368516959480582805504148310717 + (1014518334804359336761414790128165612793540915262366431025497715564729735 : Int) * 5) * (1714300056850280257449470864114017631546313681842584797402914027520741553585 : Int) = (347932603044077848173701246773444354373230440944828791635710294081971959392 : Int) * 5 * 342860011370056051489894172822803526309262736368516959480582805504148310717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082P08LogY ^ 2) * q11EdgeS002G023082P08LogH3)) = N3.frac (347932603044077848173701246773444354373230440944828791635710294081971959392) (1714300056850280257449470864114017631546313681842584797402914027520741553585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1714300056850280257449470864114017631546313681842584797402914027520741553585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1714300056850280257449470864114017631546313681842584797402914027520741553585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (347932603044077848173701246773444354373230440944828791635710294081971959392 : Int) * 1714300056850280257449470864114017631546313681842584797402914027520741553585 = (347932603044077848173701246773444354373230440944828791635710294081971959392 : Int) * 1714300056850280257449470864114017631546313681842584797402914027520741553585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082P08LogY ^ 2) * q11EdgeS002G023082P08LogH3)) = q11EdgeS002G023082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P08LogY ^ 2) 2 3 q11EdgeS002G023082P08LogH3 q11EdgeS002G023082P08LogH2 q11EdgeS002G023082P08LogH3_exact hBridge32
theorem q11EdgeS002G023082P08LogH1_exact : hsum (q11EdgeS002G023082P08LogY ^ 2) 1 5 = q11EdgeS002G023082P08LogH1 := by
  have hBridge1 : q11EdgeS002G023082P08LogY = N3.frac (183127108503) (1282638736279) := rfl
  have hInt2 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183127108503 : Int) * (183127108503 : Int) * (1645162127803390110765841 : Int) = (33535537868669534901009 : Int) * 1282638736279 * 1282638736279 := rfl
  have hBridge6 : (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) = N3.frac (33535537868669534901009) (1645162127803390110765841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P08LogY ^ 2) = (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) := pow_two q11EdgeS002G023082P08LogY
  have hBridge8 : (q11EdgeS002G023082P08LogY ^ 2) = N3.frac (33535537868669534901009) (1645162127803390110765841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P08LogH1 = N3.frac (2855305850176668014765031360702870391113661245835976563584902493781126475589186189953593385952569569) (8460904587663839104351539783695338250513854828269671641152965211000064528894379223185208829467269955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P08LogH2 = N3.frac (347932603044077848173701246773444354373230440944828791635710294081971959392) (1714300056850280257449470864114017631546313681842584797402914027520741553585) := rfl
  have hInt19 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1714300056850280257449470864114017631546313681842584797402914027520741553585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2820301529221279701450513261231779416837951609423223880384321737000021509631459741061736276489089985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33535537868669534901009 : Int) * (347932603044077848173701246773444354373230440944828791635710294081971959392 : Int) * (2820301529221279701450513261231779416837951609423223880384321737000021509631459741061736276489089985 : Int) = (11668106985129437771506033157030324758569878804250894400193585593701655319242149630619036487826528 : Int) * 1645162127803390110765841 * 1714300056850280257449470864114017631546313681842584797402914027520741553585 := rfl
  have hBridge23 : ((q11EdgeS002G023082P08LogY ^ 2) * q11EdgeS002G023082P08LogH2) = N3.frac (11668106985129437771506033157030324758569878804250894400193585593701655319242149630619036487826528) (2820301529221279701450513261231779416837951609423223880384321737000021509631459741061736276489089985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2820301529221279701450513261231779416837951609423223880384321737000021509631459741061736276489089985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8460904587663839104351539783695338250513854828269671641152965211000064528894379223185208829467269955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2820301529221279701450513261231779416837951609423223880384321737000021509631459741061736276489089985 + (11668106985129437771506033157030324758569878804250894400193585593701655319242149630619036487826528 : Int) * 3) * (8460904587663839104351539783695338250513854828269671641152965211000064528894379223185208829467269955 : Int) = (2855305850176668014765031360702870391113661245835976563584902493781126475589186189953593385952569569 : Int) * 3 * 2820301529221279701450513261231779416837951609423223880384321737000021509631459741061736276489089985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082P08LogY ^ 2) * q11EdgeS002G023082P08LogH2)) = N3.frac (2855305850176668014765031360702870391113661245835976563584902493781126475589186189953593385952569569) (8460904587663839104351539783695338250513854828269671641152965211000064528894379223185208829467269955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8460904587663839104351539783695338250513854828269671641152965211000064528894379223185208829467269955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8460904587663839104351539783695338250513854828269671641152965211000064528894379223185208829467269955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2855305850176668014765031360702870391113661245835976563584902493781126475589186189953593385952569569 : Int) * 8460904587663839104351539783695338250513854828269671641152965211000064528894379223185208829467269955 = (2855305850176668014765031360702870391113661245835976563584902493781126475589186189953593385952569569 : Int) * 8460904587663839104351539783695338250513854828269671641152965211000064528894379223185208829467269955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082P08LogY ^ 2) * q11EdgeS002G023082P08LogH2)) = q11EdgeS002G023082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P08LogY ^ 2) 1 4 q11EdgeS002G023082P08LogH2 q11EdgeS002G023082P08LogH1 q11EdgeS002G023082P08LogH2_exact hBridge32
theorem q11EdgeS002G023082P08LogH0_exact : hsum (q11EdgeS002G023082P08LogY ^ 2) 0 6 = q11EdgeS002G023082P08LogH0 := by
  have hBridge1 : q11EdgeS002G023082P08LogY = N3.frac (183127108503) (1282638736279) := rfl
  have hInt2 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183127108503 : Int) * (183127108503 : Int) * (1645162127803390110765841 : Int) = (33535537868669534901009 : Int) * 1282638736279 * 1282638736279 := rfl
  have hBridge6 : (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) = N3.frac (33535537868669534901009) (1645162127803390110765841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P08LogY ^ 2) = (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) := pow_two q11EdgeS002G023082P08LogY
  have hBridge8 : (q11EdgeS002G023082P08LogY ^ 2) = N3.frac (33535537868669534901009) (1645162127803390110765841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P08LogH0 = N3.frac (4671771337349246629127394554660391888042621656533246848843512347155913355876010719343492427060987350548043526801579380134092) (4639853264860835525254406039219229941735964611765969218290058894624168268172290987731013264731677955531019683571729513202385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P08LogH1 = N3.frac (2855305850176668014765031360702870391113661245835976563584902493781126475589186189953593385952569569) (8460904587663839104351539783695338250513854828269671641152965211000064528894379223185208829467269955) := rfl
  have hInt19 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8460904587663839104351539783695338250513854828269671641152965211000064528894379223185208829467269955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4639853264860835525254406039219229941735964611765969218290058894624168268172290987731013264731677955531019683571729513202385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33535537868669534901009 : Int) * (2855305850176668014765031360702870391113661245835976563584902493781126475589186189953593385952569569 : Int) * (4639853264860835525254406039219229941735964611765969218290058894624168268172290987731013264731677955531019683571729513202385 : Int) = (31918072488411103872988515441161946306657044767277630553453452531745087703719731612479162329309395017023843229849866931707 : Int) * 1645162127803390110765841 * 8460904587663839104351539783695338250513854828269671641152965211000064528894379223185208829467269955 := rfl
  have hBridge23 : ((q11EdgeS002G023082P08LogY ^ 2) * q11EdgeS002G023082P08LogH1) = N3.frac (31918072488411103872988515441161946306657044767277630553453452531745087703719731612479162329309395017023843229849866931707) (4639853264860835525254406039219229941735964611765969218290058894624168268172290987731013264731677955531019683571729513202385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4639853264860835525254406039219229941735964611765969218290058894624168268172290987731013264731677955531019683571729513202385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4639853264860835525254406039219229941735964611765969218290058894624168268172290987731013264731677955531019683571729513202385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4639853264860835525254406039219229941735964611765969218290058894624168268172290987731013264731677955531019683571729513202385 + (31918072488411103872988515441161946306657044767277630553453452531745087703719731612479162329309395017023843229849866931707 : Int) * 1) * (4639853264860835525254406039219229941735964611765969218290058894624168268172290987731013264731677955531019683571729513202385 : Int) = (4671771337349246629127394554660391888042621656533246848843512347155913355876010719343492427060987350548043526801579380134092 : Int) * 1 * 4639853264860835525254406039219229941735964611765969218290058894624168268172290987731013264731677955531019683571729513202385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082P08LogY ^ 2) * q11EdgeS002G023082P08LogH1)) = N3.frac (4671771337349246629127394554660391888042621656533246848843512347155913355876010719343492427060987350548043526801579380134092) (4639853264860835525254406039219229941735964611765969218290058894624168268172290987731013264731677955531019683571729513202385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4639853264860835525254406039219229941735964611765969218290058894624168268172290987731013264731677955531019683571729513202385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4639853264860835525254406039219229941735964611765969218290058894624168268172290987731013264731677955531019683571729513202385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4671771337349246629127394554660391888042621656533246848843512347155913355876010719343492427060987350548043526801579380134092 : Int) * 4639853264860835525254406039219229941735964611765969218290058894624168268172290987731013264731677955531019683571729513202385 = (4671771337349246629127394554660391888042621656533246848843512347155913355876010719343492427060987350548043526801579380134092 : Int) * 4639853264860835525254406039219229941735964611765969218290058894624168268172290987731013264731677955531019683571729513202385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082P08LogY ^ 2) * q11EdgeS002G023082P08LogH1)) = q11EdgeS002G023082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P08LogY ^ 2) 0 5 q11EdgeS002G023082P08LogH1 q11EdgeS002G023082P08LogH0 q11EdgeS002G023082P08LogH1_exact hBridge32
theorem q11EdgeS002G023082P08LogP0_exact : (q11EdgeS002G023082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G023082P08LogP0 := by
  have hBridge1 : q11EdgeS002G023082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G023082P08LogP1_exact : (q11EdgeS002G023082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G023082P08LogP1 := by
  have hBridge1 : q11EdgeS002G023082P08LogP1 = N3.frac (33535537868669534901009) (1645162127803390110765841) := rfl
  have hBridge2 : q11EdgeS002G023082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082P08LogY = N3.frac (183127108503) (1282638736279) := rfl
  have hInt4 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183127108503 : Int) * (183127108503 : Int) * (1645162127803390110765841 : Int) = (33535537868669534901009 : Int) * 1282638736279 * 1282638736279 := rfl
  have hBridge8 : (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) = N3.frac (33535537868669534901009) (1645162127803390110765841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P08LogY ^ 2) = (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) := pow_two q11EdgeS002G023082P08LogY
  have hBridge10 : (q11EdgeS002G023082P08LogY ^ 2) = N3.frac (33535537868669534901009) (1645162127803390110765841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33535537868669534901009 : Int) * (1645162127803390110765841 : Int) = (33535537868669534901009 : Int) * 1 * 1645162127803390110765841 := rfl
  have hBridge15 : (q11EdgeS002G023082P08LogP0 * (q11EdgeS002G023082P08LogY ^ 2)) = N3.frac (33535537868669534901009) (1645162127803390110765841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33535537868669534901009 : Int) * 1645162127803390110765841 = (33535537868669534901009 : Int) * 1645162127803390110765841 := rfl
  have hBridge19 : (q11EdgeS002G023082P08LogP0 * (q11EdgeS002G023082P08LogY ^ 2)) = q11EdgeS002G023082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P08LogY ^ 2) 0 q11EdgeS002G023082P08LogP0 q11EdgeS002G023082P08LogP1 q11EdgeS002G023082P08LogP0_exact hBridge19
theorem q11EdgeS002G023082P08LogP2_exact : (q11EdgeS002G023082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G023082P08LogP2 := by
  have hBridge1 : q11EdgeS002G023082P08LogP2 = N3.frac (1124632300140968411477918178801293131429218081) (2706558426758578096522028827083964271051532437281) := rfl
  have hBridge2 : q11EdgeS002G023082P08LogP1 = N3.frac (33535537868669534901009) (1645162127803390110765841) := rfl
  have hBridge3 : q11EdgeS002G023082P08LogY = N3.frac (183127108503) (1282638736279) := rfl
  have hInt4 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183127108503 : Int) * (183127108503 : Int) * (1645162127803390110765841 : Int) = (33535537868669534901009 : Int) * 1282638736279 * 1282638736279 := rfl
  have hBridge8 : (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) = N3.frac (33535537868669534901009) (1645162127803390110765841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P08LogY ^ 2) = (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) := pow_two q11EdgeS002G023082P08LogY
  have hBridge10 : (q11EdgeS002G023082P08LogY ^ 2) = N3.frac (33535537868669534901009) (1645162127803390110765841) := hBridge9.trans hBridge8
  have hInt11 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2706558426758578096522028827083964271051532437281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33535537868669534901009 : Int) * (33535537868669534901009 : Int) * (2706558426758578096522028827083964271051532437281 : Int) = (1124632300140968411477918178801293131429218081 : Int) * 1645162127803390110765841 * 1645162127803390110765841 := rfl
  have hBridge15 : (q11EdgeS002G023082P08LogP1 * (q11EdgeS002G023082P08LogY ^ 2)) = N3.frac (1124632300140968411477918178801293131429218081) (2706558426758578096522028827083964271051532437281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2706558426758578096522028827083964271051532437281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2706558426758578096522028827083964271051532437281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1124632300140968411477918178801293131429218081 : Int) * 2706558426758578096522028827083964271051532437281 = (1124632300140968411477918178801293131429218081 : Int) * 2706558426758578096522028827083964271051532437281 := rfl
  have hBridge19 : (q11EdgeS002G023082P08LogP1 * (q11EdgeS002G023082P08LogY ^ 2)) = q11EdgeS002G023082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P08LogY ^ 2) 1 q11EdgeS002G023082P08LogP1 q11EdgeS002G023082P08LogP2 q11EdgeS002G023082P08LogP1_exact hBridge19
theorem q11EdgeS002G023082P08LogP3_exact : (q11EdgeS002G023082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G023082P08LogP3 := by
  have hBridge1 : q11EdgeS002G023082P08LogP3 = N3.frac (37715149089706368477055938193120624583645969276038444462552607943729) (4452727420390338331037586660036409432587827745045674798449127344209718321) := rfl
  have hBridge2 : q11EdgeS002G023082P08LogP2 = N3.frac (1124632300140968411477918178801293131429218081) (2706558426758578096522028827083964271051532437281) := rfl
  have hBridge3 : q11EdgeS002G023082P08LogY = N3.frac (183127108503) (1282638736279) := rfl
  have hInt4 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183127108503 : Int) * (183127108503 : Int) * (1645162127803390110765841 : Int) = (33535537868669534901009 : Int) * 1282638736279 * 1282638736279 := rfl
  have hBridge8 : (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) = N3.frac (33535537868669534901009) (1645162127803390110765841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P08LogY ^ 2) = (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) := pow_two q11EdgeS002G023082P08LogY
  have hBridge10 : (q11EdgeS002G023082P08LogY ^ 2) = N3.frac (33535537868669534901009) (1645162127803390110765841) := hBridge9.trans hBridge8
  have hInt11 : (2706558426758578096522028827083964271051532437281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4452727420390338331037586660036409432587827745045674798449127344209718321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1124632300140968411477918178801293131429218081 : Int) * (33535537868669534901009 : Int) * (4452727420390338331037586660036409432587827745045674798449127344209718321 : Int) = (37715149089706368477055938193120624583645969276038444462552607943729 : Int) * 2706558426758578096522028827083964271051532437281 * 1645162127803390110765841 := rfl
  have hBridge15 : (q11EdgeS002G023082P08LogP2 * (q11EdgeS002G023082P08LogY ^ 2)) = N3.frac (37715149089706368477055938193120624583645969276038444462552607943729) (4452727420390338331037586660036409432587827745045674798449127344209718321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4452727420390338331037586660036409432587827745045674798449127344209718321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4452727420390338331037586660036409432587827745045674798449127344209718321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37715149089706368477055938193120624583645969276038444462552607943729 : Int) * 4452727420390338331037586660036409432587827745045674798449127344209718321 = (37715149089706368477055938193120624583645969276038444462552607943729 : Int) * 4452727420390338331037586660036409432587827745045674798449127344209718321 := rfl
  have hBridge19 : (q11EdgeS002G023082P08LogP2 * (q11EdgeS002G023082P08LogY ^ 2)) = q11EdgeS002G023082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P08LogY ^ 2) 2 q11EdgeS002G023082P08LogP2 q11EdgeS002G023082P08LogP3 q11EdgeS002G023082P08LogP2_exact hBridge19
theorem q11EdgeS002G023082P08LogP4_exact : (q11EdgeS002G023082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G023082P08LogP4 := by
  have hBridge1 : q11EdgeS002G023082P08LogP4 = N3.frac (1264797810520365257675387134308826728482557775867559455177282146947994997196831383057322561) (7325458517457869354416917561640985498280393790709672416582653862337718206834960366394120198672961) := rfl
  have hBridge2 : q11EdgeS002G023082P08LogP3 = N3.frac (37715149089706368477055938193120624583645969276038444462552607943729) (4452727420390338331037586660036409432587827745045674798449127344209718321) := rfl
  have hBridge3 : q11EdgeS002G023082P08LogY = N3.frac (183127108503) (1282638736279) := rfl
  have hInt4 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183127108503 : Int) * (183127108503 : Int) * (1645162127803390110765841 : Int) = (33535537868669534901009 : Int) * 1282638736279 * 1282638736279 := rfl
  have hBridge8 : (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) = N3.frac (33535537868669534901009) (1645162127803390110765841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P08LogY ^ 2) = (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) := pow_two q11EdgeS002G023082P08LogY
  have hBridge10 : (q11EdgeS002G023082P08LogY ^ 2) = N3.frac (33535537868669534901009) (1645162127803390110765841) := hBridge9.trans hBridge8
  have hInt11 : (4452727420390338331037586660036409432587827745045674798449127344209718321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7325458517457869354416917561640985498280393790709672416582653862337718206834960366394120198672961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37715149089706368477055938193120624583645969276038444462552607943729 : Int) * (33535537868669534901009 : Int) * (7325458517457869354416917561640985498280393790709672416582653862337718206834960366394120198672961 : Int) = (1264797810520365257675387134308826728482557775867559455177282146947994997196831383057322561 : Int) * 4452727420390338331037586660036409432587827745045674798449127344209718321 * 1645162127803390110765841 := rfl
  have hBridge15 : (q11EdgeS002G023082P08LogP3 * (q11EdgeS002G023082P08LogY ^ 2)) = N3.frac (1264797810520365257675387134308826728482557775867559455177282146947994997196831383057322561) (7325458517457869354416917561640985498280393790709672416582653862337718206834960366394120198672961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7325458517457869354416917561640985498280393790709672416582653862337718206834960366394120198672961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7325458517457869354416917561640985498280393790709672416582653862337718206834960366394120198672961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1264797810520365257675387134308826728482557775867559455177282146947994997196831383057322561 : Int) * 7325458517457869354416917561640985498280393790709672416582653862337718206834960366394120198672961 = (1264797810520365257675387134308826728482557775867559455177282146947994997196831383057322561 : Int) * 7325458517457869354416917561640985498280393790709672416582653862337718206834960366394120198672961 := rfl
  have hBridge19 : (q11EdgeS002G023082P08LogP3 * (q11EdgeS002G023082P08LogY ^ 2)) = q11EdgeS002G023082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P08LogY ^ 2) 3 q11EdgeS002G023082P08LogP3 q11EdgeS002G023082P08LogP4 q11EdgeS002G023082P08LogP3_exact hBridge19
theorem q11EdgeS002G023082P08LogP5_exact : (q11EdgeS002G023082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G023082P08LogP5 := by
  have hBridge1 : q11EdgeS002G023082P08LogP5 = N3.frac (42415674870916024160827675585749873862102582961393899303087803721211370429971381518048862091649988968651717364049) (12051566921716455909751703997972025822690817173418101865688464661361476021226729838262372116186176507872778398887609125201) := rfl
  have hBridge2 : q11EdgeS002G023082P08LogP4 = N3.frac (1264797810520365257675387134308826728482557775867559455177282146947994997196831383057322561) (7325458517457869354416917561640985498280393790709672416582653862337718206834960366394120198672961) := rfl
  have hBridge3 : q11EdgeS002G023082P08LogY = N3.frac (183127108503) (1282638736279) := rfl
  have hInt4 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183127108503 : Int) * (183127108503 : Int) * (1645162127803390110765841 : Int) = (33535537868669534901009 : Int) * 1282638736279 * 1282638736279 := rfl
  have hBridge8 : (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) = N3.frac (33535537868669534901009) (1645162127803390110765841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P08LogY ^ 2) = (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) := pow_two q11EdgeS002G023082P08LogY
  have hBridge10 : (q11EdgeS002G023082P08LogY ^ 2) = N3.frac (33535537868669534901009) (1645162127803390110765841) := hBridge9.trans hBridge8
  have hInt11 : (7325458517457869354416917561640985498280393790709672416582653862337718206834960366394120198672961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12051566921716455909751703997972025822690817173418101865688464661361476021226729838262372116186176507872778398887609125201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1264797810520365257675387134308826728482557775867559455177282146947994997196831383057322561 : Int) * (33535537868669534901009 : Int) * (12051566921716455909751703997972025822690817173418101865688464661361476021226729838262372116186176507872778398887609125201 : Int) = (42415674870916024160827675585749873862102582961393899303087803721211370429971381518048862091649988968651717364049 : Int) * 7325458517457869354416917561640985498280393790709672416582653862337718206834960366394120198672961 * 1645162127803390110765841 := rfl
  have hBridge15 : (q11EdgeS002G023082P08LogP4 * (q11EdgeS002G023082P08LogY ^ 2)) = N3.frac (42415674870916024160827675585749873862102582961393899303087803721211370429971381518048862091649988968651717364049) (12051566921716455909751703997972025822690817173418101865688464661361476021226729838262372116186176507872778398887609125201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12051566921716455909751703997972025822690817173418101865688464661361476021226729838262372116186176507872778398887609125201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12051566921716455909751703997972025822690817173418101865688464661361476021226729838262372116186176507872778398887609125201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42415674870916024160827675585749873862102582961393899303087803721211370429971381518048862091649988968651717364049 : Int) * 12051566921716455909751703997972025822690817173418101865688464661361476021226729838262372116186176507872778398887609125201 = (42415674870916024160827675585749873862102582961393899303087803721211370429971381518048862091649988968651717364049 : Int) * 12051566921716455909751703997972025822690817173418101865688464661361476021226729838262372116186176507872778398887609125201 := rfl
  have hBridge19 : (q11EdgeS002G023082P08LogP4 * (q11EdgeS002G023082P08LogY ^ 2)) = q11EdgeS002G023082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P08LogY ^ 2) 4 q11EdgeS002G023082P08LogP4 q11EdgeS002G023082P08LogP5 q11EdgeS002G023082P08LogP4_exact hBridge19
theorem q11EdgeS002G023082P08LogP6_exact : (q11EdgeS002G023082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G023082P08LogP6 := by
  have hBridge1 : q11EdgeS002G023082P08LogP6 = N3.frac (1422432470858779114769368125918005586147577188889733781542539925460184634638997183789199058840227708687359900614900550897068393630425441) (19826781480295996779528562356217885546955289988513962658676318890424134007883892445147529072004530621037850805085058369214023117041720622163059041) := rfl
  have hBridge2 : q11EdgeS002G023082P08LogP5 = N3.frac (42415674870916024160827675585749873862102582961393899303087803721211370429971381518048862091649988968651717364049) (12051566921716455909751703997972025822690817173418101865688464661361476021226729838262372116186176507872778398887609125201) := rfl
  have hBridge3 : q11EdgeS002G023082P08LogY = N3.frac (183127108503) (1282638736279) := rfl
  have hInt4 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183127108503 : Int) * (183127108503 : Int) * (1645162127803390110765841 : Int) = (33535537868669534901009 : Int) * 1282638736279 * 1282638736279 := rfl
  have hBridge8 : (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) = N3.frac (33535537868669534901009) (1645162127803390110765841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P08LogY ^ 2) = (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) := pow_two q11EdgeS002G023082P08LogY
  have hBridge10 : (q11EdgeS002G023082P08LogY ^ 2) = N3.frac (33535537868669534901009) (1645162127803390110765841) := hBridge9.trans hBridge8
  have hInt11 : (12051566921716455909751703997972025822690817173418101865688464661361476021226729838262372116186176507872778398887609125201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19826781480295996779528562356217885546955289988513962658676318890424134007883892445147529072004530621037850805085058369214023117041720622163059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42415674870916024160827675585749873862102582961393899303087803721211370429971381518048862091649988968651717364049 : Int) * (33535537868669534901009 : Int) * (19826781480295996779528562356217885546955289988513962658676318890424134007883892445147529072004530621037850805085058369214023117041720622163059041 : Int) = (1422432470858779114769368125918005586147577188889733781542539925460184634638997183789199058840227708687359900614900550897068393630425441 : Int) * 12051566921716455909751703997972025822690817173418101865688464661361476021226729838262372116186176507872778398887609125201 * 1645162127803390110765841 := rfl
  have hBridge15 : (q11EdgeS002G023082P08LogP5 * (q11EdgeS002G023082P08LogY ^ 2)) = N3.frac (1422432470858779114769368125918005586147577188889733781542539925460184634638997183789199058840227708687359900614900550897068393630425441) (19826781480295996779528562356217885546955289988513962658676318890424134007883892445147529072004530621037850805085058369214023117041720622163059041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19826781480295996779528562356217885546955289988513962658676318890424134007883892445147529072004530621037850805085058369214023117041720622163059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19826781480295996779528562356217885546955289988513962658676318890424134007883892445147529072004530621037850805085058369214023117041720622163059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1422432470858779114769368125918005586147577188889733781542539925460184634638997183789199058840227708687359900614900550897068393630425441 : Int) * 19826781480295996779528562356217885546955289988513962658676318890424134007883892445147529072004530621037850805085058369214023117041720622163059041 = (1422432470858779114769368125918005586147577188889733781542539925460184634638997183789199058840227708687359900614900550897068393630425441 : Int) * 19826781480295996779528562356217885546955289988513962658676318890424134007883892445147529072004530621037850805085058369214023117041720622163059041 := rfl
  have hBridge19 : (q11EdgeS002G023082P08LogP5 * (q11EdgeS002G023082P08LogY ^ 2)) = q11EdgeS002G023082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P08LogY ^ 2) 5 q11EdgeS002G023082P08LogP5 q11EdgeS002G023082P08LogP6 q11EdgeS002G023082P08LogP5_exact hBridge19
def q11EdgeS002G023082P08LogPositive : QI := ⟨((316122523603 : Rat) / 1099511627776), ((316122523651 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G023082P08LogPositive_exact : logPos q11EdgeS002G023082P08LogArgument q11EdgeS002G023082P08LogK = q11EdgeS002G023082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G023082P08LogArgument q11EdgeS002G023082P08LogK q11EdgeS002G023082P08LogDown q11EdgeS002G023082P08LogUp q11EdgeS002G023082P08LogY q11EdgeS002G023082P08LogH0 q11EdgeS002G023082P08LogP6 q11EdgeS002G023082P08LogPositive
    q11EdgeS002G023082P08LogDown_exact q11EdgeS002G023082P08LogUp_exact q11EdgeS002G023082P08LogY_exact q11EdgeS002G023082P08LogH0_exact q11EdgeS002G023082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P08LogDown = N3.frac (732882922391) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G023082P08LogUp = N3.frac (1465765844783) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G023082P08LogY = N3.frac (183127108503) (1282638736279) := rfl
  have hBridge7 : q11EdgeS002G023082P08LogH0 = N3.frac (4671771337349246629127394554660391888042621656533246848843512347155913355876010719343492427060987350548043526801579380134092) (4639853264860835525254406039219229941735964611765969218290058894624168268172290987731013264731677955531019683571729513202385) := rfl
  have hBridge8 : q11EdgeS002G023082P08LogP6 = N3.frac (1422432470858779114769368125918005586147577188889733781542539925460184634638997183789199058840227708687359900614900550897068393630425441) (19826781480295996779528562356217885546955289988513962658676318890424134007883892445147529072004530621037850805085058369214023117041720622163059041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (732882922391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732882922390 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G023082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1282638736279 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1282638736278 rfl
  have hInt15 : (0 : Int) * 1282638736279 ≤ (183127108503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183127108503 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G023082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4639853264860835525254406039219229941735964611765969218290058894624168268172290987731013264731677955531019683571729513202385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5951255528161094354912380552120898804303736449120567612645174633869226814139959289547567547451625492901509445320717599864314942768825415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (183127108503 : Int) * (4671771337349246629127394554660391888042621656533246848843512347155913355876010719343492427060987350548043526801579380134092 : Int) * (5951255528161094354912380552120898804303736449120567612645174633869226814139959289547567547451625492901509445320717599864314942768825415 : Int) = (855527976595960903857519382820984949598082204384541494515048725665241148579573067616006818617356243942122063446959615697583348373384276 : Int) * 1282638736279 * 4639853264860835525254406039219229941735964611765969218290058894624168268172290987731013264731677955531019683571729513202385 := rfl
  have hBridge21 : (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogH0) = N3.frac (855527976595960903857519382820984949598082204384541494515048725665241148579573067616006818617356243942122063446959615697583348373384276) (5951255528161094354912380552120898804303736449120567612645174633869226814139959289547567547451625492901509445320717599864314942768825415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5951255528161094354912380552120898804303736449120567612645174633869226814139959289547567547451625492901509445320717599864314942768825415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5951255528161094354912380552120898804303736449120567612645174633869226814139959289547567547451625492901509445320717599864314942768825415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (855527976595960903857519382820984949598082204384541494515048725665241148579573067616006818617356243942122063446959615697583348373384276 : Int) * (5951255528161094354912380552120898804303736449120567612645174633869226814139959289547567547451625492901509445320717599864314942768825415 : Int) = (1711055953191921807715038765641969899196164408769082989030097451330482297159146135232013637234712487884244126893919231395166696746768552 : Int) * 1 * 5951255528161094354912380552120898804303736449120567612645174633869226814139959289547567547451625492901509445320717599864314942768825415 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogH0)) = N3.frac (1711055953191921807715038765641969899196164408769082989030097451330482297159146135232013637234712487884244126893919231395166696746768552) (5951255528161094354912380552120898804303736449120567612645174633869226814139959289547567547451625492901509445320717599864314942768825415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19826781480295996779528562356217885546955289988513962658676318890424134007883892445147529072004530621037850805085058369214023117041720622163059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (25430597942366738248157168997964959355924191866981529489671188676517226718195143228803582014635304753130548008060442013793627209327885047730999687825105648439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (183127108503 : Int) * (1422432470858779114769368125918005586147577188889733781542539925460184634638997183789199058840227708687359900614900550897068393630425441 : Int) * (25430597942366738248157168997964959355924191866981529489671188676517226718195143228803582014635304753130548008060442013793627209327885047730999687825105648439 : Int) = (260485945429146028540480366615736375455807481640378004315325207639956763793949049510876088727699860950017232224516189602681917704970833816058624823 : Int) * 1282638736279 * 19826781480295996779528562356217885546955289988513962658676318890424134007883892445147529072004530621037850805085058369214023117041720622163059041 := rfl
  have hBridge31 : (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogP6) = N3.frac (260485945429146028540480366615736375455807481640378004315325207639956763793949049510876088727699860950017232224516189602681917704970833816058624823) (25430597942366738248157168997964959355924191866981529489671188676517226718195143228803582014635304753130548008060442013793627209327885047730999687825105648439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1282638736279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (183127108503 : Int) * (183127108503 : Int) * (1645162127803390110765841 : Int) = (33535537868669534901009 : Int) * 1282638736279 * 1282638736279 := rfl
  have hBridge36 : (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) = N3.frac (33535537868669534901009) (1645162127803390110765841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G023082P08LogY ^ 2) = (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogY) := pow_two q11EdgeS002G023082P08LogY
  have hBridge38 : (q11EdgeS002G023082P08LogY ^ 2) = N3.frac (33535537868669534901009) (1645162127803390110765841) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1645162127803390110765841 - (33535537868669534901009 : Int) * 1) * (1645162127803390110765841 : Int) = (1611626589934720575864832 : Int) * 1 * 1645162127803390110765841 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G023082P08LogY ^ 2)) = N3.frac (1611626589934720575864832) (1645162127803390110765841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (25430597942366738248157168997964959355924191866981529489671188676517226718195143228803582014635304753130548008060442013793627209327885047730999687825105648439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1645162127803390110765841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24912212084884205018483372187189898267633914781762531414039637055781557186661115298413303068767121910996437617975978238640787493531562461622813609267694665728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1611626589934720575864832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (260485945429146028540480366615736375455807481640378004315325207639956763793949049510876088727699860950017232224516189602681917704970833816058624823 : Int) * 1645162127803390110765841 * (24912212084884205018483372187189898267633914781762531414039637055781557186661115298413303068767121910996437617975978238640787493531562461622813609267694665728 : Int) = (260485945429146028540480366615736375455807481640378004315325207639956763793949049510876088727699860950017232224516189602681917704970833816058624823 : Int) * 25430597942366738248157168997964959355924191866981529489671188676517226718195143228803582014635304753130548008060442013793627209327885047730999687825105648439 * (1611626589934720575864832 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogP6) / ((1 : Rat) - (q11EdgeS002G023082P08LogY ^ 2))) = N3.frac (260485945429146028540480366615736375455807481640378004315325207639956763793949049510876088727699860950017232224516189602681917704970833816058624823) (24912212084884205018483372187189898267633914781762531414039637055781557186661115298413303068767121910996437617975978238640787493531562461622813609267694665728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24912212084884205018483372187189898267633914781762531414039637055781557186661115298413303068767121910996437617975978238640787493531562461622813609267694665728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12456106042442102509241686093594949133816957390881265707019818527890778593330557649206651534383560955498218808987989119320393746765781230811406804633847332864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (260485945429146028540480366615736375455807481640378004315325207639956763793949049510876088727699860950017232224516189602681917704970833816058624823 : Int) * (12456106042442102509241686093594949133816957390881265707019818527890778593330557649206651534383560955498218808987989119320393746765781230811406804633847332864 : Int) = (260485945429146028540480366615736375455807481640378004315325207639956763793949049510876088727699860950017232224516189602681917704970833816058624823 : Int) * 1 * 24912212084884205018483372187189898267633914781762531414039637055781557186661115298413303068767121910996437617975978238640787493531562461622813609267694665728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogP6) / ((1 : Rat) - (q11EdgeS002G023082P08LogY ^ 2)))) = N3.frac (260485945429146028540480366615736375455807481640378004315325207639956763793949049510876088727699860950017232224516189602681917704970833816058624823) (12456106042442102509241686093594949133816957390881265707019818527890778593330557649206651534383560955498218808987989119320393746765781230811406804633847332864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G023082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G023082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G023082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G023082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1465765844783 : Int) * 549755813888 - (732882922391 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G023082P08LogUp - q11EdgeS002G023082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1465765844782 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (732882922391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1465765844782 : Int) = (1 : Int) * 1099511627776 * (732882922391 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G023082P08LogUp - q11EdgeS002G023082P08LogDown) / q11EdgeS002G023082P08LogDown) = N3.frac (1) (1465765844782) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5951255528161094354912380552120898804303736449120567612645174633869226814139959289547567547451625492901509445320717599864314942768825415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (12456106042442102509241686093594949133816957390881265707019818527890778593330557649206651534383560955498218808987989119320393746765781230811406804633847332864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1711055953191921807715038765641969899196164408769082989030097451330482297159146135232013637234712487884244126893919231395166696746768552 : Int) * 12456106042442102509241686093594949133816957390881265707019818527890778593330557649206651534383560955498218808987989119320393746765781230811406804633847332864 - (260485945429146028540480366615736375455807481640378004315325207639956763793949049510876088727699860950017232224516189602681917704970833816058624823 : Int) * 5951255528161094354912380552120898804303736449120567612645174633869226814139959289547567547451625492901509445320717599864314942768825415) * (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 : Int) = (1378791635414812816623280773735742526783018016481877045613099431098026623997626267406061850852261353376551990344814510487290256646748572664668260479946799624777 : Int) * 5951255528161094354912380552120898804303736449120567612645174633869226814139959289547567547451625492901509445320717599864314942768825415 * 12456106042442102509241686093594949133816957390881265707019818527890778593330557649206651534383560955498218808987989119320393746765781230811406804633847332864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogP6) / ((1 : Rat) - (q11EdgeS002G023082P08LogY ^ 2))))) = N3.frac (1378791635414812816623280773735742526783018016481877045613099431098026623997626267406061850852261353376551990344814510487290256646748572664668260479946799624777) (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G023082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1378791635414812816623280773735742526783018016481877045613099431098026623997626267406061850852261353376551990344814510487290256646748572664668260479946799624777 : Int) * 1 + (0 : Int) * 4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640) * (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 : Int) = (1378791635414812816623280773735742526783018016481877045613099431098026623997626267406061850852261353376551990344814510487290256646748572664668260479946799624777 : Int) * 4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogP6) / ((1 : Rat) - (q11EdgeS002G023082P08LogY ^ 2))))) + ((q11EdgeS002G023082P08LogK : Rat) * L2.lo)) = N3.frac (1378791635414812816623280773735742526783018016481877045613099431098026623997626267406061850852261353376551990344814510487290256646748572664668260479946799624777) (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5951255528161094354912380552120898804303736449120567612645174633869226814139959289547567547451625492901509445320717599864314942768825415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (12456106042442102509241686093594949133816957390881265707019818527890778593330557649206651534383560955498218808987989119320393746765781230811406804633847332864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1711055953191921807715038765641969899196164408769082989030097451330482297159146135232013637234712487884244126893919231395166696746768552 : Int) * 12456106042442102509241686093594949133816957390881265707019818527890778593330557649206651534383560955498218808987989119320393746765781230811406804633847332864 + (260485945429146028540480366615736375455807481640378004315325207639956763793949049510876088727699860950017232224516189602681917704970833816058624823 : Int) * 5951255528161094354912380552120898804303736449120567612645174633869226814139959289547567547451625492901509445320717599864314942768825415) * (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 : Int) = (1378791635615386994603723215711912409077135025582848806476190494420827033880392975527402618975635941696880883276327779300167722640813649297495802518311940738487 : Int) * 5951255528161094354912380552120898804303736449120567612645174633869226814139959289547567547451625492901509445320717599864314942768825415 * 12456106042442102509241686093594949133816957390881265707019818527890778593330557649206651534383560955498218808987989119320393746765781230811406804633847332864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogP6) / ((1 : Rat) - (q11EdgeS002G023082P08LogY ^ 2))))) = N3.frac (1378791635615386994603723215711912409077135025582848806476190494420827033880392975527402618975635941696880883276327779300167722640813649297495802518311940738487) (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1465765844782 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1378791635615386994603723215711912409077135025582848806476190494420827033880392975527402618975635941696880883276327779300167722640813649297495802518311940738487 : Int) * 1465765844782 + (1 : Int) * 4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640) * (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 : Int) = (1378791635618658731930262877442974027178493833109582893144936223170557314981791644725167405601604350945220807709486417791903733178115261677225238274569045102007 : Int) * 4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 * 1465765844782 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogP6) / ((1 : Rat) - (q11EdgeS002G023082P08LogY ^ 2))))) + ((q11EdgeS002G023082P08LogUp - q11EdgeS002G023082P08LogDown) / q11EdgeS002G023082P08LogDown)) = N3.frac (1378791635618658731930262877442974027178493833109582893144936223170557314981791644725167405601604350945220807709486417791903733178115261677225238274569045102007) (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G023082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1378791635618658731930262877442974027178493833109582893144936223170557314981791644725167405601604350945220807709486417791903733178115261677225238274569045102007 : Int) * 1 + (0 : Int) * 4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640) * (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 : Int) = (1378791635618658731930262877442974027178493833109582893144936223170557314981791644725167405601604350945220807709486417791903733178115261677225238274569045102007 : Int) * 4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogP6) / ((1 : Rat) - (q11EdgeS002G023082P08LogY ^ 2))))) + ((q11EdgeS002G023082P08LogUp - q11EdgeS002G023082P08LogDown) / q11EdgeS002G023082P08LogDown)) + ((q11EdgeS002G023082P08LogK : Rat) * L2.hi)) = N3.frac (1378791635618658731930262877442974027178493833109582893144936223170557314981791644725167405601604350945220807709486417791903733178115261677225238274569045102007) (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (316122523603 : Int) * 4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 ≤ (1378791635414812816623280773735742526783018016481877045613099431098026623997626267406061850852261353376551990344814510487290256646748572664668260479946799624777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3574797945911166772386336844718741517927764282362235226938001047684217331378589647741299070904593167845444464055816165531902959117381584141864557760866819244032 rfl
  have hInt114 : (1378791635414812816623280773735742526783018016481877045613099431098026623997626267406061850852261353376551990344814510487290256646748572664668260479946799624777 : Int) * 1099511627776 < ((316122523603 : Int)+1) * 4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1220802880429042693671712301315313898591764313127052070264629085553732427053675047203261769833077800021369777404559645406448633387444189720527062023164403908607 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogP6) / ((1 : Rat) - (q11EdgeS002G023082P08LogY ^ 2))))) + ((q11EdgeS002G023082P08LogK : Rat) * L2.lo))) = N3.frac (316122523603) 1099511627776 := root129_rdn_cert (316122523603 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((316122523651 : Int)-1) * 4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 < (1378791635618658731930262877442974027178493833109582893144936223170557314981791644725167405601604350945220807709486417791903733178115261677225238274569045102007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2312513262589849452896978123410539827881663694609275493248657485218300141973128472160546479508319396188438512092301306938740669530666971521650171600810574610431 rfl
  have hInt118 : (1378791635618658731930262877442974027178493833109582893144936223170557314981791644725167405601604350945220807709486417791903733178115261677225238274569045102007 : Int) * 1099511627776 ≤ (316122523651 : Int) * 4795600826340209466058049146034055416519528595489287297202630133237949758432264694944560840737670967866814241460375810938351592504825773862391619784031223152640 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2483087563750360013161071022623515588637864900880011803953972648019649616459136222784014361229351571678375729368074503999610922974158802340741448183220648542208 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogP6) / ((1 : Rat) - (q11EdgeS002G023082P08LogY ^ 2))))) + ((q11EdgeS002G023082P08LogUp - q11EdgeS002G023082P08LogDown) / q11EdgeS002G023082P08LogDown)) + ((q11EdgeS002G023082P08LogK : Rat) * L2.hi))) = N3.frac (316122523651) 1099511627776 := root129_rup_cert (316122523651 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G023082P08LogPositive.lo = N3.frac (316122523603) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G023082P08LogPositive.hi = N3.frac (316122523651) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (316122523603 : Int) * 1099511627776 = (316122523603 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogP6) / ((1 : Rat) - (q11EdgeS002G023082P08LogY ^ 2))))) + ((q11EdgeS002G023082P08LogK : Rat) * L2.lo))) = q11EdgeS002G023082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (316122523651 : Int) * 1099511627776 = (316122523651 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P08LogY * q11EdgeS002G023082P08LogP6) / ((1 : Rat) - (q11EdgeS002G023082P08LogY ^ 2))))) + ((q11EdgeS002G023082P08LogUp - q11EdgeS002G023082P08LogDown) / q11EdgeS002G023082P08LogDown)) + ((q11EdgeS002G023082P08LogK : Rat) * L2.hi))) = q11EdgeS002G023082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G023082P08LogValue : QI := ⟨((316122523603 : Rat) / 1099511627776), ((316122523651 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G023082P08LogValue_exact : logI q11EdgeS002G023082P08LogArgument = q11EdgeS002G023082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G023082P08LogArgument q11EdgeS002G023082P08LogK q11EdgeS002G023082P08LogPositive q11EdgeS002G023082P08LogValue q11EdgeS002G023082P08LogK_exact q11EdgeS002G023082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P08LogArgument = N3.frac (33750806958760767567347125377110312549137681) (25317416714321952595474113293215092025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25317416714321952595474113293215092025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25317416714321952595474113293215092024999999 rfl
  have hInt7 : (0 : Int) * 25317416714321952595474113293215092025000000 < (33750806958760767567347125377110312549137681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33750806958760767567347125377110312549137680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G023082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082P08LogPositive.lo = N3.frac (316122523603) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G023082P08LogPositive.hi = N3.frac (316122523651) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G023082P08LogValue.lo = N3.frac (316122523603) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G023082P08LogValue.hi = N3.frac (316122523651) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (316122523603 : Int) * 1099511627776 = (316122523603 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G023082P08LogPositive.lo = q11EdgeS002G023082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (316122523651 : Int) * 1099511627776 = (316122523651 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G023082P08LogPositive.hi = q11EdgeS002G023082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G023082P08AtanMagnitude : Rat := ((5737695497983943351959 : Rat) / 910855274550000000000)
def q11EdgeS002G023082P08AtanReduced : Rat := ((910855274550000000000 : Rat) / 5737695497983943351959)
def q11EdgeS002G023082P08AtanRatio : Rat := ((-2094274399783943351959 : Rat) / 23861637266485773407836)
def q11EdgeS002G023082P08AtanDown : Rat := ((-12062662699 : Rat) / 137438953472)
def q11EdgeS002G023082P08AtanUp : Rat := ((-96501301591 : Rat) / 1099511627776)
def q11EdgeS002G023082P08AtanIndex : Nat := 1
theorem q11EdgeS002G023082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G023082P08AtanArgument = q11EdgeS002G023082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G023082P08AtanArgument = N3.frac (5737695497983943351959) (910855274550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt5 : (0 : Int) * 910855274550000000000 ≤ (5737695497983943351959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5737695497983943351959 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G023082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G023082P08AtanMagnitude = N3.frac (5737695497983943351959) (910855274550000000000) := rfl
  have hInt8 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5737695497983943351959 : Int) * 910855274550000000000 = (5737695497983943351959 : Int) * 910855274550000000000 := rfl
  have hBridge11 : q11EdgeS002G023082P08AtanArgument = q11EdgeS002G023082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G023082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G023082P08AtanMagnitude = q11EdgeS002G023082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G023082P08AtanMagnitude = N3.frac (5737695497983943351959) (910855274550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt5 : (1 : Int) * 910855274550000000000 < (5737695497983943351959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4826840223433943351958 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G023082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5737695497983943351959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5737695497983943351959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 910855274550000000000 * (5737695497983943351959 : Int) = (910855274550000000000 : Int) * 1 * (5737695497983943351959 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G023082P08AtanMagnitude) = N3.frac (910855274550000000000) (5737695497983943351959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G023082P08AtanReduced = N3.frac (910855274550000000000) (5737695497983943351959) := rfl
  have hInt14 : (5737695497983943351959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5737695497983943351959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (910855274550000000000 : Int) * 5737695497983943351959 = (910855274550000000000 : Int) * 5737695497983943351959 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G023082P08AtanMagnitude) = q11EdgeS002G023082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G023082P08AtanIndex_exact : atIdx q11EdgeS002G023082P08AtanReduced = q11EdgeS002G023082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G023082P08AtanReduced = N3.frac (910855274550000000000) (5737695497983943351959) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5737695497983943351959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5737695497983943351958 rfl
  have hInt12 : (1 : Int) * 5737695497983943351959 ≤ (910855274550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1549146698416056648041 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G023082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5737695497983943351959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5737695497983943351958 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (910855274550000000000 : Int) * 8 < (3 : Int) * 5737695497983943351959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9926244297551830055876 rfl
  have hBridge25 : q11EdgeS002G023082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G023082P08AtanIndex]
theorem q11EdgeS002G023082P08AtanRatio_exact : (q11EdgeS002G023082P08AtanReduced - (q11EdgeS002G023082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G023082P08AtanReduced * ((q11EdgeS002G023082P08AtanIndex : Rat) / 4)) = q11EdgeS002G023082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G023082P08AtanReduced = N3.frac (910855274550000000000) (5737695497983943351959) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G023082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G023082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G023082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G023082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5737695497983943351959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22950781991935773407836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((910855274550000000000 : Int) * 4 - (1 : Int) * 5737695497983943351959) * (22950781991935773407836 : Int) = (-2094274399783943351959 : Int) * 5737695497983943351959 * 4 := rfl
  have hBridge16 : (q11EdgeS002G023082P08AtanReduced - ((q11EdgeS002G023082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2094274399783943351959) (22950781991935773407836) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5737695497983943351959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5737695497983943351959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (910855274550000000000 : Int) * (1 : Int) * (5737695497983943351959 : Int) = (227713818637500000000 : Int) * 5737695497983943351959 * 4 := rfl
  have hBridge22 : (q11EdgeS002G023082P08AtanReduced * ((q11EdgeS002G023082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (227713818637500000000) (5737695497983943351959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5737695497983943351959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5737695497983943351959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5737695497983943351959 + (227713818637500000000 : Int) * 1) * (5737695497983943351959 : Int) = (5965409316621443351959 : Int) * 1 * 5737695497983943351959 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G023082P08AtanReduced * ((q11EdgeS002G023082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5965409316621443351959) (5737695497983943351959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22950781991935773407836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5737695497983943351959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23861637266485773407836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5965409316621443351959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2094274399783943351959 : Int) * 5737695497983943351959 * (23861637266485773407836 : Int) = (-2094274399783943351959 : Int) * 22950781991935773407836 * (5965409316621443351959 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082P08AtanReduced - ((q11EdgeS002G023082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082P08AtanReduced * ((q11EdgeS002G023082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2094274399783943351959) (23861637266485773407836) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G023082P08AtanRatio = N3.frac (-2094274399783943351959) (23861637266485773407836) := rfl
  have hInt35 : (23861637266485773407836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23861637266485773407836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2094274399783943351959 : Int) * 23861637266485773407836 = (-2094274399783943351959 : Int) * 23861637266485773407836 := rfl
  have hBridge38 : ((q11EdgeS002G023082P08AtanReduced - ((q11EdgeS002G023082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082P08AtanReduced * ((q11EdgeS002G023082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G023082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G023082P08AtanDown_exact : rdn q11EdgeS002G023082P08AtanRatio = q11EdgeS002G023082P08AtanDown := by
  have hBridge1 : q11EdgeS002G023082P08AtanRatio = N3.frac (-2094274399783943351959) (23861637266485773407836) := rfl
  have hInt2 : 0 < (23861637266485773407836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-96501301592 : Int) * 23861637266485773407836 ≤ (-2094274399783943351959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16001155986341683661728 rfl
  have hInt4 : (-2094274399783943351959 : Int) * 1099511627776 < ((-96501301592 : Int)+1) * 23861637266485773407836 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7860481280144089746107 rfl
  have hBridge5 : (rdn q11EdgeS002G023082P08AtanRatio) = N3.frac (-96501301592) 1099511627776 := root129_rdn_cert (-96501301592 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082P08AtanDown = N3.frac (-12062662699) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-96501301592 : Int) * 137438953472 = (-12062662699 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G023082P08AtanRatio) = q11EdgeS002G023082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G023082P08AtanUp_exact : rup q11EdgeS002G023082P08AtanRatio = q11EdgeS002G023082P08AtanUp := by
  have hBridge1 : q11EdgeS002G023082P08AtanRatio = N3.frac (-2094274399783943351959) (23861637266485773407836) := rfl
  have hInt2 : 0 < (23861637266485773407836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-96501301591 : Int)-1) * 23861637266485773407836 < (-2094274399783943351959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16001155986341683661727 rfl
  have hInt4 : (-2094274399783943351959 : Int) * 1099511627776 ≤ (-96501301591 : Int) * 23861637266485773407836 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7860481280144089746108 rfl
  have hBridge5 : (rup q11EdgeS002G023082P08AtanRatio) = N3.frac (-96501301591) 1099511627776 := root129_rup_cert (-96501301591 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082P08AtanUp = N3.frac (-96501301591) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-96501301591 : Int) * 1099511627776 = (-96501301591 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G023082P08AtanRatio) = q11EdgeS002G023082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G023082P08AtanH0 : Rat := ((8311706489109120164071975048297396234050831512383436370183064002598374672781809428230280571962289191024349928768957 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS002G023082P08AtanH1 : Rat := ((146372612265941683759826135829722571205680587000210361570990784384589017007256145792823341403 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS002G023082P08AtanH2 : Rat := ((4645263895749316807647938809321967805930264450626440915830297172342477 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS002G023082P08AtanH3 : Rat := ((35114074741566500410048093966114995078530007439 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G023082P08AtanH4 : Rat := ((206474554763755775721215 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G023082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082P08AtanP1 : Rat := ((145507831389845964601 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G023082P08AtanP2 : Rat := ((21172528995775842618368456977684145089201 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G023082P08AtanP3 : Rat := ((3080768779213976010997030153571051986316183706434601033373801 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G023082P08AtanP4 : Rat := ((448275984076968810691527681675332082882299497716589229328696846113831844246818401 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G023082P08AtanP5 : Rat := ((65227666307188852118322225669266388505928735763382879513881789161897472418637607749109942863121423001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G023082P08AtanP6 : Rat := ((9491136270979572069315008050968745804473379008623379221639718290325217121725909769109350649753566225182587690612593187601 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G023082P08AtanH6_exact : hsum (-q11EdgeS002G023082P08AtanDown ^ 2) 6 0 = q11EdgeS002G023082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G023082P08AtanDown = N3.frac (-12062662699) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12062662699 : Int) * (-12062662699 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (145507831389845964601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P08AtanDown ^ 2) = (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) := pow_two q11EdgeS002G023082P08AtanDown
  have hBridge8 : (q11EdgeS002G023082P08AtanDown ^ 2) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P08AtanDown ^ 2)) = N3.frac (-145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G023082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G023082P08AtanH5_exact : hsum (-q11EdgeS002G023082P08AtanDown ^ 2) 5 1 = q11EdgeS002G023082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G023082P08AtanDown = N3.frac (-12062662699) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12062662699 : Int) * (-12062662699 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (145507831389845964601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P08AtanDown ^ 2) = (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) := pow_two q11EdgeS002G023082P08AtanDown
  have hBridge8 : (q11EdgeS002G023082P08AtanDown ^ 2) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P08AtanDown ^ 2)) = N3.frac (-145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-145507831389845964601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P08AtanDown ^ 2)) * q11EdgeS002G023082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082P08AtanDown ^ 2)) * q11EdgeS002G023082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082P08AtanDown ^ 2)) * q11EdgeS002G023082P08AtanH6)) = q11EdgeS002G023082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P08AtanDown ^ 2) 5 0 q11EdgeS002G023082P08AtanH6 q11EdgeS002G023082P08AtanH5 q11EdgeS002G023082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6739f56093f4679e : q11EdgeS002G023082P08AtanH4 = N3.frac (206474554763755775721215) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G023082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P08AtanH4_exact : hsum (-q11EdgeS002G023082P08AtanDown ^ 2) 4 2 = q11EdgeS002G023082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G023082P08AtanDown = N3.frac (-12062662699) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12062662699 : Int) * (-12062662699 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (145507831389845964601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P08AtanDown ^ 2) = (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) := pow_two q11EdgeS002G023082P08AtanDown
  have hBridge8 : (q11EdgeS002G023082P08AtanDown ^ 2) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P08AtanDown ^ 2)) = N3.frac (-145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P08AtanH4 = N3.frac (206474554763755775721215) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6739f56093f4679e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-145507831389845964601 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-145507831389845964601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P08AtanDown ^ 2)) * q11EdgeS002G023082P08AtanH5) = N3.frac (-145507831389845964601) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-145507831389845964601 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206474554763755775721215 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082P08AtanDown ^ 2)) * q11EdgeS002G023082P08AtanH5)) = N3.frac (206474554763755775721215) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206474554763755775721215 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206474554763755775721215 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082P08AtanDown ^ 2)) * q11EdgeS002G023082P08AtanH5)) = q11EdgeS002G023082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P08AtanDown ^ 2) 4 1 q11EdgeS002G023082P08AtanH5 q11EdgeS002G023082P08AtanH4 q11EdgeS002G023082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8fdcb61acf09f5bd : q11EdgeS002G023082P08AtanH3 = N3.frac (35114074741566500410048093966114995078530007439) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G023082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P08AtanH3_exact : hsum (-q11EdgeS002G023082P08AtanDown ^ 2) 3 3 = q11EdgeS002G023082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G023082P08AtanDown = N3.frac (-12062662699) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12062662699 : Int) * (-12062662699 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (145507831389845964601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P08AtanDown ^ 2) = (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) := pow_two q11EdgeS002G023082P08AtanDown
  have hBridge8 : (q11EdgeS002G023082P08AtanDown ^ 2) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P08AtanDown ^ 2)) = N3.frac (-145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P08AtanH3 = N3.frac (35114074741566500410048093966114995078530007439) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8fdcb61acf09f5bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P08AtanH4 = N3.frac (206474554763755775721215) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6739f56093f4679e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-145507831389845964601 : Int) * (206474554763755775721215 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-30043664700858092306354825394287078134710215 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P08AtanDown ^ 2)) * q11EdgeS002G023082P08AtanH4) = N3.frac (-30043664700858092306354825394287078134710215) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-30043664700858092306354825394287078134710215 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35114074741566500410048093966114995078530007439 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082P08AtanDown ^ 2)) * q11EdgeS002G023082P08AtanH4)) = N3.frac (35114074741566500410048093966114995078530007439) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35114074741566500410048093966114995078530007439 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35114074741566500410048093966114995078530007439 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082P08AtanDown ^ 2)) * q11EdgeS002G023082P08AtanH4)) = q11EdgeS002G023082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P08AtanDown ^ 2) 3 2 q11EdgeS002G023082P08AtanH4 q11EdgeS002G023082P08AtanH3 q11EdgeS002G023082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c3b3a5ebc1b2a92f : q11EdgeS002G023082P08AtanH2 = N3.frac (4645263895749316807647938809321967805930264450626440915830297172342477) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G023082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P08AtanH2_exact : hsum (-q11EdgeS002G023082P08AtanDown ^ 2) 2 4 = q11EdgeS002G023082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G023082P08AtanDown = N3.frac (-12062662699) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12062662699 : Int) * (-12062662699 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (145507831389845964601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P08AtanDown ^ 2) = (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) := pow_two q11EdgeS002G023082P08AtanDown
  have hBridge8 : (q11EdgeS002G023082P08AtanDown ^ 2) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P08AtanDown ^ 2)) = N3.frac (-145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P08AtanH2 = N3.frac (4645263895749316807647938809321967805930264450626440915830297172342477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c3b3a5ebc1b2a92f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P08AtanH3 = N3.frac (35114074741566500410048093966114995078530007439) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8fdcb61acf09f5bd
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-145507831389845964601 : Int) * (35114074741566500410048093966114995078530007439 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-5109372866906307355624310900836641655474164115742653304180660666839 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P08AtanDown ^ 2)) * q11EdgeS002G023082P08AtanH3) = N3.frac (-5109372866906307355624310900836641655474164115742653304180660666839) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-5109372866906307355624310900836641655474164115742653304180660666839 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4645263895749316807647938809321967805930264450626440915830297172342477 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082P08AtanDown ^ 2)) * q11EdgeS002G023082P08AtanH3)) = N3.frac (4645263895749316807647938809321967805930264450626440915830297172342477) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4645263895749316807647938809321967805930264450626440915830297172342477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4645263895749316807647938809321967805930264450626440915830297172342477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082P08AtanDown ^ 2)) * q11EdgeS002G023082P08AtanH3)) = q11EdgeS002G023082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P08AtanDown ^ 2) 2 3 q11EdgeS002G023082P08AtanH3 q11EdgeS002G023082P08AtanH2 q11EdgeS002G023082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7a966162525e2079 : q11EdgeS002G023082P08AtanH1 = N3.frac (146372612265941683759826135829722571205680587000210361570990784384589017007256145792823341403) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G023082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P08AtanH1_exact : hsum (-q11EdgeS002G023082P08AtanDown ^ 2) 1 5 = q11EdgeS002G023082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G023082P08AtanDown = N3.frac (-12062662699) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12062662699 : Int) * (-12062662699 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (145507831389845964601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P08AtanDown ^ 2) = (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) := pow_two q11EdgeS002G023082P08AtanDown
  have hBridge8 : (q11EdgeS002G023082P08AtanDown ^ 2) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P08AtanDown ^ 2)) = N3.frac (-145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P08AtanH1 = N3.frac (146372612265941683759826135829722571205680587000210361570990784384589017007256145792823341403) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7a966162525e2079
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P08AtanH2 = N3.frac (4645263895749316807647938809321967805930264450626440915830297172342477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c3b3a5ebc1b2a92f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-145507831389845964601 : Int) * (4645263895749316807647938809321967805930264450626440915830297172342477 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-675922275704030592677287302329414795222287667549411521805604303180383069409722684790656677 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P08AtanDown ^ 2)) * q11EdgeS002G023082P08AtanH2) = N3.frac (-675922275704030592677287302329414795222287667549411521805604303180383069409722684790656677) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-675922275704030592677287302329414795222287667549411521805604303180383069409722684790656677 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146372612265941683759826135829722571205680587000210361570990784384589017007256145792823341403 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082P08AtanDown ^ 2)) * q11EdgeS002G023082P08AtanH2)) = N3.frac (146372612265941683759826135829722571205680587000210361570990784384589017007256145792823341403) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146372612265941683759826135829722571205680587000210361570990784384589017007256145792823341403 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146372612265941683759826135829722571205680587000210361570990784384589017007256145792823341403 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082P08AtanDown ^ 2)) * q11EdgeS002G023082P08AtanH2)) = q11EdgeS002G023082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P08AtanDown ^ 2) 1 4 q11EdgeS002G023082P08AtanH2 q11EdgeS002G023082P08AtanH1 q11EdgeS002G023082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1e21773979b0903f : q11EdgeS002G023082P08AtanH0 = N3.frac (8311706489109120164071975048297396234050831512383436370183064002598374672781809428230280571962289191024349928768957) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G023082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P08AtanH0_exact : hsum (-q11EdgeS002G023082P08AtanDown ^ 2) 0 6 = q11EdgeS002G023082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G023082P08AtanDown = N3.frac (-12062662699) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12062662699 : Int) * (-12062662699 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (145507831389845964601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P08AtanDown ^ 2) = (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) := pow_two q11EdgeS002G023082P08AtanDown
  have hBridge8 : (q11EdgeS002G023082P08AtanDown ^ 2) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P08AtanDown ^ 2)) = N3.frac (-145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P08AtanH0 = N3.frac (8311706489109120164071975048297396234050831512383436370183064002598374672781809428230280571962289191024349928768957) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1e21773979b0903f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P08AtanH1 = N3.frac (146372612265941683759826135829722571205680587000210361570990784384589017007256145792823341403) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7a966162525e2079
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-145507831389845964601 : Int) * (146372612265941683759826135829722571205680587000210361570990784384589017007256145792823341403 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-21298361385683941796364426006657833002470280351107862265717530953348101768839666529877666146611730325440475675203 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P08AtanDown ^ 2)) * q11EdgeS002G023082P08AtanH1) = N3.frac (-21298361385683941796364426006657833002470280351107862265717530953348101768839666529877666146611730325440475675203) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-21298361385683941796364426006657833002470280351107862265717530953348101768839666529877666146611730325440475675203 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8311706489109120164071975048297396234050831512383436370183064002598374672781809428230280571962289191024349928768957 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082P08AtanDown ^ 2)) * q11EdgeS002G023082P08AtanH1)) = N3.frac (8311706489109120164071975048297396234050831512383436370183064002598374672781809428230280571962289191024349928768957) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8311706489109120164071975048297396234050831512383436370183064002598374672781809428230280571962289191024349928768957 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8311706489109120164071975048297396234050831512383436370183064002598374672781809428230280571962289191024349928768957 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082P08AtanDown ^ 2)) * q11EdgeS002G023082P08AtanH1)) = q11EdgeS002G023082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P08AtanDown ^ 2) 0 5 q11EdgeS002G023082P08AtanH1 q11EdgeS002G023082P08AtanH0 q11EdgeS002G023082P08AtanH1_exact hBridge33
theorem q11EdgeS002G023082P08AtanP0_exact : (q11EdgeS002G023082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G023082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G023082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ec02d25721f67151 : q11EdgeS002G023082P08AtanP1 = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G023082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P08AtanP1_exact : (q11EdgeS002G023082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G023082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G023082P08AtanP1 = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ec02d25721f67151
  have hBridge2 : q11EdgeS002G023082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082P08AtanDown = N3.frac (-12062662699) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12062662699 : Int) * (-12062662699 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (145507831389845964601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P08AtanDown ^ 2) = (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) := pow_two q11EdgeS002G023082P08AtanDown
  have hBridge10 : (q11EdgeS002G023082P08AtanDown ^ 2) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (145507831389845964601 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (145507831389845964601 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P08AtanP0 * (q11EdgeS002G023082P08AtanDown ^ 2)) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (145507831389845964601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (145507831389845964601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P08AtanP0 * (q11EdgeS002G023082P08AtanDown ^ 2)) = q11EdgeS002G023082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P08AtanDown ^ 2) 0 q11EdgeS002G023082P08AtanP0 q11EdgeS002G023082P08AtanP1 q11EdgeS002G023082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_94e920e7f40b6674 : q11EdgeS002G023082P08AtanP2 = N3.frac (21172528995775842618368456977684145089201) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G023082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P08AtanP2_exact : (q11EdgeS002G023082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G023082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G023082P08AtanP2 = N3.frac (21172528995775842618368456977684145089201) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_94e920e7f40b6674
  have hBridge2 : q11EdgeS002G023082P08AtanP1 = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ec02d25721f67151
  have hBridge3 : q11EdgeS002G023082P08AtanDown = N3.frac (-12062662699) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12062662699 : Int) * (-12062662699 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (145507831389845964601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P08AtanDown ^ 2) = (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) := pow_two q11EdgeS002G023082P08AtanDown
  have hBridge10 : (q11EdgeS002G023082P08AtanDown ^ 2) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (145507831389845964601 : Int) * (145507831389845964601 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (21172528995775842618368456977684145089201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P08AtanP1 * (q11EdgeS002G023082P08AtanDown ^ 2)) = N3.frac (21172528995775842618368456977684145089201) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21172528995775842618368456977684145089201 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (21172528995775842618368456977684145089201 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P08AtanP1 * (q11EdgeS002G023082P08AtanDown ^ 2)) = q11EdgeS002G023082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P08AtanDown ^ 2) 1 q11EdgeS002G023082P08AtanP1 q11EdgeS002G023082P08AtanP2 q11EdgeS002G023082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e9d96462bf209d7f : q11EdgeS002G023082P08AtanP3 = N3.frac (3080768779213976010997030153571051986316183706434601033373801) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G023082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P08AtanP3_exact : (q11EdgeS002G023082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G023082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G023082P08AtanP3 = N3.frac (3080768779213976010997030153571051986316183706434601033373801) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e9d96462bf209d7f
  have hBridge2 : q11EdgeS002G023082P08AtanP2 = N3.frac (21172528995775842618368456977684145089201) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_94e920e7f40b6674
  have hBridge3 : q11EdgeS002G023082P08AtanDown = N3.frac (-12062662699) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12062662699 : Int) * (-12062662699 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (145507831389845964601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P08AtanDown ^ 2) = (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) := pow_two q11EdgeS002G023082P08AtanDown
  have hBridge10 : (q11EdgeS002G023082P08AtanDown ^ 2) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21172528995775842618368456977684145089201 : Int) * (145507831389845964601 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (3080768779213976010997030153571051986316183706434601033373801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P08AtanP2 * (q11EdgeS002G023082P08AtanDown ^ 2)) = N3.frac (3080768779213976010997030153571051986316183706434601033373801) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3080768779213976010997030153571051986316183706434601033373801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (3080768779213976010997030153571051986316183706434601033373801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P08AtanP2 * (q11EdgeS002G023082P08AtanDown ^ 2)) = q11EdgeS002G023082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P08AtanDown ^ 2) 2 q11EdgeS002G023082P08AtanP2 q11EdgeS002G023082P08AtanP3 q11EdgeS002G023082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f1395d71e33d52e0 : q11EdgeS002G023082P08AtanP4 = N3.frac (448275984076968810691527681675332082882299497716589229328696846113831844246818401) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G023082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P08AtanP4_exact : (q11EdgeS002G023082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G023082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G023082P08AtanP4 = N3.frac (448275984076968810691527681675332082882299497716589229328696846113831844246818401) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f1395d71e33d52e0
  have hBridge2 : q11EdgeS002G023082P08AtanP3 = N3.frac (3080768779213976010997030153571051986316183706434601033373801) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e9d96462bf209d7f
  have hBridge3 : q11EdgeS002G023082P08AtanDown = N3.frac (-12062662699) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12062662699 : Int) * (-12062662699 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (145507831389845964601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P08AtanDown ^ 2) = (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) := pow_two q11EdgeS002G023082P08AtanDown
  have hBridge10 : (q11EdgeS002G023082P08AtanDown ^ 2) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3080768779213976010997030153571051986316183706434601033373801 : Int) * (145507831389845964601 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (448275984076968810691527681675332082882299497716589229328696846113831844246818401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P08AtanP3 * (q11EdgeS002G023082P08AtanDown ^ 2)) = N3.frac (448275984076968810691527681675332082882299497716589229328696846113831844246818401) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (448275984076968810691527681675332082882299497716589229328696846113831844246818401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (448275984076968810691527681675332082882299497716589229328696846113831844246818401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P08AtanP3 * (q11EdgeS002G023082P08AtanDown ^ 2)) = q11EdgeS002G023082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P08AtanDown ^ 2) 3 q11EdgeS002G023082P08AtanP3 q11EdgeS002G023082P08AtanP4 q11EdgeS002G023082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bc37ecdeee56fdb0 : q11EdgeS002G023082P08AtanP5 = N3.frac (65227666307188852118322225669266388505928735763382879513881789161897472418637607749109942863121423001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G023082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P08AtanP5_exact : (q11EdgeS002G023082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G023082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G023082P08AtanP5 = N3.frac (65227666307188852118322225669266388505928735763382879513881789161897472418637607749109942863121423001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bc37ecdeee56fdb0
  have hBridge2 : q11EdgeS002G023082P08AtanP4 = N3.frac (448275984076968810691527681675332082882299497716589229328696846113831844246818401) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f1395d71e33d52e0
  have hBridge3 : q11EdgeS002G023082P08AtanDown = N3.frac (-12062662699) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12062662699 : Int) * (-12062662699 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (145507831389845964601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P08AtanDown ^ 2) = (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) := pow_two q11EdgeS002G023082P08AtanDown
  have hBridge10 : (q11EdgeS002G023082P08AtanDown ^ 2) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (448275984076968810691527681675332082882299497716589229328696846113831844246818401 : Int) * (145507831389845964601 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (65227666307188852118322225669266388505928735763382879513881789161897472418637607749109942863121423001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P08AtanP4 * (q11EdgeS002G023082P08AtanDown ^ 2)) = N3.frac (65227666307188852118322225669266388505928735763382879513881789161897472418637607749109942863121423001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65227666307188852118322225669266388505928735763382879513881789161897472418637607749109942863121423001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (65227666307188852118322225669266388505928735763382879513881789161897472418637607749109942863121423001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P08AtanP4 * (q11EdgeS002G023082P08AtanDown ^ 2)) = q11EdgeS002G023082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P08AtanDown ^ 2) 4 q11EdgeS002G023082P08AtanP4 q11EdgeS002G023082P08AtanP5 q11EdgeS002G023082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ec6904e9230c26e2 : q11EdgeS002G023082P08AtanP6 = N3.frac (9491136270979572069315008050968745804473379008623379221639718290325217121725909769109350649753566225182587690612593187601) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G023082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P08AtanP6_exact : (q11EdgeS002G023082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G023082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G023082P08AtanP6 = N3.frac (9491136270979572069315008050968745804473379008623379221639718290325217121725909769109350649753566225182587690612593187601) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_ec6904e9230c26e2
  have hBridge2 : q11EdgeS002G023082P08AtanP5 = N3.frac (65227666307188852118322225669266388505928735763382879513881789161897472418637607749109942863121423001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bc37ecdeee56fdb0
  have hBridge3 : q11EdgeS002G023082P08AtanDown = N3.frac (-12062662699) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12062662699 : Int) * (-12062662699 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (145507831389845964601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P08AtanDown ^ 2) = (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanDown) := pow_two q11EdgeS002G023082P08AtanDown
  have hBridge10 : (q11EdgeS002G023082P08AtanDown ^ 2) = N3.frac (145507831389845964601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65227666307188852118322225669266388505928735763382879513881789161897472418637607749109942863121423001 : Int) * (145507831389845964601 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (9491136270979572069315008050968745804473379008623379221639718290325217121725909769109350649753566225182587690612593187601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P08AtanP5 * (q11EdgeS002G023082P08AtanDown ^ 2)) = N3.frac (9491136270979572069315008050968745804473379008623379221639718290325217121725909769109350649753566225182587690612593187601) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9491136270979572069315008050968745804473379008623379221639718290325217121725909769109350649753566225182587690612593187601 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (9491136270979572069315008050968745804473379008623379221639718290325217121725909769109350649753566225182587690612593187601 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P08AtanP5 * (q11EdgeS002G023082P08AtanDown ^ 2)) = q11EdgeS002G023082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P08AtanDown ^ 2) 5 q11EdgeS002G023082P08AtanP5 q11EdgeS002G023082P08AtanP6 q11EdgeS002G023082P08AtanP5_exact hBridge19
def q11EdgeS002G023082P08AtanSeries : QI := ⟨((-24620474243053984119631575916749377554334427974435392842657446100359258343384704229119869839172029490029948053161119765329185225528684475717132343091 : Rat) / (45045 * 2 ^ 481)), ((-24620474242797405946940404641298645003329216427443427193680144940443357132608888897732143512724529516511037178405198853644431115269241567956161407181 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G023082P08AtanShifted : QI := ⟨((4222575674099555276491419830722593070425612264525713144660963089568205463387367870333655839656463893094363956563137550903829227699431134047653694603782913998662973 : Rat) / (4295825958251953125 * 2 ^ 481)), ((4222575674124024477889663537353935770549928264115261098643038167889784034014353251686369024618550126514944594342936143952719506201790329096393390359540642884932291 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS002G023082P08AtanPositive : QI := ⟨((37907716345268952121253646308514195711669673218699656296597193115847986600937643752065608780058398438890304699343007512666899081408325199794469255823209068818804029 : Rat) / (4295825958251953125 * 2 ^ 481)), ((37907716345293421322785994899721366840122106633923391163347103432947053522900584491204810374039131239043596355124834567020353267641133843741834758448925237352387267 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS002G023082P08AtanValue : QI := ⟨((777003295515 : Rat) / 549755813888), ((194250823879 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_aced10cac5836d18 : q11EdgeS002G023082P08AtanSeries.lo = N3.frac (-24620474243053984119631575916749377554334427974435392842657446100359258343384704229119869839172029490029948053161119765329185225528684475717132343091) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G023082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5e4b286bd151373 : q11EdgeS002G023082P08AtanSeries.hi = N3.frac (-24620474242797405946940404641298645003329216427443427193680144940443357132608888897732143512724529516511037178405198853644431115269241567956161407181) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G023082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P08AtanSeries_exact : atser q11EdgeS002G023082P08AtanRatio = q11EdgeS002G023082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G023082P08AtanRatio q11EdgeS002G023082P08AtanDown q11EdgeS002G023082P08AtanUp q11EdgeS002G023082P08AtanH0 q11EdgeS002G023082P08AtanP6 q11EdgeS002G023082P08AtanSeries
    q11EdgeS002G023082P08AtanDown_exact q11EdgeS002G023082P08AtanUp_exact q11EdgeS002G023082P08AtanH0_exact q11EdgeS002G023082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P08AtanDown = N3.frac (-12062662699) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G023082P08AtanUp = N3.frac (-96501301591) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G023082P08AtanH0 = N3.frac (8311706489109120164071975048297396234050831512383436370183064002598374672781809428230280571962289191024349928768957) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1e21773979b0903f
  have hBridge7 : q11EdgeS002G023082P08AtanP6 = N3.frac (9491136270979572069315008050968745804473379008623379221639718290325217121725909769109350649753566225182587690612593187601) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_ec6904e9230c26e2
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-12062662699 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12062662698 rfl
  have hBridge11 : q11EdgeS002G023082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-12062662699 : Int) * (8311706489109120164071975048297396234050831512383436370183064002598374672781809428230280571962289191024349928768957 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-100261311831212833543859773366355725011308038954361434488047201945673053243391463155639923037713891059220311486484604593034943 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanH0) = N3.frac (-100261311831212833543859773366355725011308038954361434488047201945673053243391463155639923037713891059220311486484604593034943) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G023082P08AtanDown) = N3.frac (12062662699) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12062662699) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12062662699 : Int) * (9491136270979572069315008050968745804473379008623379221639718290325217121725909769109350649753566225182587690612593187601 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (114488375467071240191508390097305380830433776305810835876205083437574049153319274273675066534893756846736234999849080303736091995099 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G023082P08AtanDown) * q11EdgeS002G023082P08AtanP6) = N3.frac (114488375467071240191508390097305380830433776305810835876205083437574049153319274273675066534893756846736234999849080303736091995099) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (114488375467071240191508390097305380830433776305810835876205083437574049153319274273675066534893756846736234999849080303736091995099 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (114488375467071240191508390097305380830433776305810835876205083437574049153319274273675066534893756846736234999849080303736091995099 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G023082P08AtanDown) * q11EdgeS002G023082P08AtanP6) / (13 : Rat)) = N3.frac (114488375467071240191508390097305380830433776305810835876205083437574049153319274273675066534893756846736234999849080303736091995099) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-100261311831212833543859773366355725011308038954361434488047201945673053243391463155639923037713891059220311486484604593034943 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (114488375467071240191508390097305380830433776305810835876205083437574049153319274273675066534893756846736234999849080303736091995099 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-24620474243053984119631575916749377554334427974435392842657446100359258343384704229119869839172029490029948053161119765329185225528684475717132343091 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanH0) - (((-q11EdgeS002G023082P08AtanDown) * q11EdgeS002G023082P08AtanP6) / (13 : Rat))) = N3.frac (-24620474243053984119631575916749377554334427974435392842657446100359258343384704229119869839172029490029948053161119765329185225528684475717132343091) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-100261311831212833543859773366355725011308038954361434488047201945673053243391463155639923037713891059220311486484604593034943 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (114488375467071240191508390097305380830433776305810835876205083437574049153319274273675066534893756846736234999849080303736091995099 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-24620474243053190715189589113054850401191053648146237936587646831266636242156481840959237336601312921818861239426171883220636271402179584599606307021 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanH0) + (((-q11EdgeS002G023082P08AtanDown) * q11EdgeS002G023082P08AtanP6) / (13 : Rat))) = N3.frac (-24620474243053190715189589113054850401191053648146237936587646831266636242156481840959237336601312921818861239426171883220636271402179584599606307021) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-96501301591 : Int) * 137438953472 - (-12062662699 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS002G023082P08AtanUp - q11EdgeS002G023082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-24620474243053190715189589113054850401191053648146237936587646831266636242156481840959237336601312921818861239426171883220636271402179584599606307021 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-24620474242797405946940404641298645003329216427443427193680144940443357132608888897732143512724529516511037178405198853644431115269241567956161407181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanH0) + (((-q11EdgeS002G023082P08AtanDown) * q11EdgeS002G023082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G023082P08AtanUp - q11EdgeS002G023082P08AtanDown)) = N3.frac (-24620474242797405946940404641298645003329216427443427193680144940443357132608888897732143512724529516511037178405198853644431115269241567956161407181) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G023082P08AtanSeries.lo = N3.frac (-24620474243053984119631575916749377554334427974435392842657446100359258343384704229119869839172029490029948053161119765329185225528684475717132343091) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aced10cac5836d18
  have hBridge53 : q11EdgeS002G023082P08AtanSeries.hi = N3.frac (-24620474242797405946940404641298645003329216427443427193680144940443357132608888897732143512724529516511037178405198853644431115269241567956161407181) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c5e4b286bd151373
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-24620474243053984119631575916749377554334427974435392842657446100359258343384704229119869839172029490029948053161119765329185225528684475717132343091 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-24620474243053984119631575916749377554334427974435392842657446100359258343384704229119869839172029490029948053161119765329185225528684475717132343091 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanH0) - (((-q11EdgeS002G023082P08AtanDown) * q11EdgeS002G023082P08AtanP6) / (13 : Rat))) = q11EdgeS002G023082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-24620474242797405946940404641298645003329216427443427193680144940443357132608888897732143512724529516511037178405198853644431115269241567956161407181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-24620474242797405946940404641298645003329216427443427193680144940443357132608888897732143512724529516511037178405198853644431115269241567956161407181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G023082P08AtanDown * q11EdgeS002G023082P08AtanH0) + (((-q11EdgeS002G023082P08AtanDown) * q11EdgeS002G023082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G023082P08AtanUp - q11EdgeS002G023082P08AtanDown)) = q11EdgeS002G023082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3bc49041d08a64d8 : q11EdgeS002G023082P08AtanShifted.lo = N3.frac (4222575674099555276491419830722593070425612264525713144660963089568205463387367870333655839656463893094363956563137550903829227699431134047653694603782913998662973) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G023082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9596a601b6800316 : q11EdgeS002G023082P08AtanShifted.hi = N3.frac (4222575674124024477889663537353935770549928264115261098643038167889784034014353251686369024618550126514944594342936143952719506201790329096393390359540642884932291) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G023082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P08AtanShifted_exact : atanS q11EdgeS002G023082P08AtanReduced = q11EdgeS002G023082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G023082P08AtanReduced q11EdgeS002G023082P08AtanRatio q11EdgeS002G023082P08AtanIndex q11EdgeS002G023082P08AtanSeries q11EdgeS002G023082P08AtanShifted
    q11EdgeS002G023082P08AtanIndex_exact q11EdgeS002G023082P08AtanRatio_exact q11EdgeS002G023082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G023082P08AtanSeries.lo = N3.frac (-24620474243053984119631575916749377554334427974435392842657446100359258343384704229119869839172029490029948053161119765329185225528684475717132343091) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aced10cac5836d18
  have hBridge9 : q11EdgeS002G023082P08AtanSeries.hi = N3.frac (-24620474242797405946940404641298645003329216427443427193680144940443357132608888897732143512724529516511037178405198853644431115269241567956161407181) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c5e4b286bd151373
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-24620474243053984119631575916749377554334427974435392842657446100359258343384704229119869839172029490029948053161119765329185225528684475717132343091 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (4222575674099555276491419830722593070425612264525713144660963089568205463387367870333655839656463893094363956563137550903829227699431134047653694603782913998662973 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G023082P08AtanSeries.lo) = N3.frac (4222575674099555276491419830722593070425612264525713144660963089568205463387367870333655839656463893094363956563137550903829227699431134047653694603782913998662973) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-24620474242797405946940404641298645003329216427443427193680144940443357132608888897732143512724529516511037178405198853644431115269241567956161407181 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (4222575674124024477889663537353935770549928264115261098643038167889784034014353251686369024618550126514944594342936143952719506201790329096393390359540642884932291 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G023082P08AtanSeries.hi) = N3.frac (4222575674124024477889663537353935770549928264115261098643038167889784034014353251686369024618550126514944594342936143952719506201790329096393390359540642884932291) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G023082P08AtanShifted.lo = N3.frac (4222575674099555276491419830722593070425612264525713144660963089568205463387367870333655839656463893094363956563137550903829227699431134047653694603782913998662973) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3bc49041d08a64d8
  have hBridge21 : q11EdgeS002G023082P08AtanShifted.hi = N3.frac (4222575674124024477889663537353935770549928264115261098643038167889784034014353251686369024618550126514944594342936143952719506201790329096393390359540642884932291) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9596a601b6800316
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4222575674099555276491419830722593070425612264525713144660963089568205463387367870333655839656463893094363956563137550903829227699431134047653694603782913998662973 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4222575674099555276491419830722593070425612264525713144660963089568205463387367870333655839656463893094363956563137550903829227699431134047653694603782913998662973 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G023082P08AtanSeries.lo) = q11EdgeS002G023082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4222575674124024477889663537353935770549928264115261098643038167889784034014353251686369024618550126514944594342936143952719506201790329096393390359540642884932291 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4222575674124024477889663537353935770549928264115261098643038167889784034014353251686369024618550126514944594342936143952719506201790329096393390359540642884932291 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G023082P08AtanSeries.hi) = q11EdgeS002G023082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G023082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_34b9c68dfef2cf72 : q11EdgeS002G023082P08AtanPositive.lo = N3.frac (37907716345268952121253646308514195711669673218699656296597193115847986600937643752065608780058398438890304699343007512666899081408325199794469255823209068818804029) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G023082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ecea262ede99478 : q11EdgeS002G023082P08AtanPositive.hi = N3.frac (37907716345293421322785994899721366840122106633923391163347103432947053522900584491204810374039131239043596355124834567020353267641133843741834758448925237352387267) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G023082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P08AtanPositive_exact : atanP q11EdgeS002G023082P08AtanMagnitude = q11EdgeS002G023082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G023082P08AtanMagnitude q11EdgeS002G023082P08AtanReduced q11EdgeS002G023082P08AtanShifted q11EdgeS002G023082P08AtanPositive
    q11EdgeS002G023082P08AtanReduced_exact q11EdgeS002G023082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P08AtanMagnitude = N3.frac (5737695497983943351959) (910855274550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt7 : (1 : Int) * 910855274550000000000 < (5737695497983943351959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4826840223433943351958 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G023082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G023082P08AtanShifted.lo = N3.frac (4222575674099555276491419830722593070425612264525713144660963089568205463387367870333655839656463893094363956563137550903829227699431134047653694603782913998662973) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3bc49041d08a64d8
  have hBridge24 : q11EdgeS002G023082P08AtanShifted.hi = N3.frac (4222575674124024477889663537353935770549928264115261098643038167889784034014353251686369024618550126514944594342936143952719506201790329096393390359540642884932291) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9596a601b6800316
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (4222575674124024477889663537353935770549928264115261098643038167889784034014353251686369024618550126514944594342936143952719506201790329096393390359540642884932291 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (37907716345268952121253646308514195711669673218699656296597193115847986600937643752065608780058398438890304699343007512666899081408325199794469255823209068818804029 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082P08AtanShifted.hi) = N3.frac (37907716345268952121253646308514195711669673218699656296597193115847986600937643752065608780058398438890304699343007512666899081408325199794469255823209068818804029) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (4222575674099555276491419830722593070425612264525713144660963089568205463387367870333655839656463893094363956563137550903829227699431134047653694603782913998662973 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (37907716345293421322785994899721366840122106633923391163347103432947053522900584491204810374039131239043596355124834567020353267641133843741834758448925237352387267 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082P08AtanShifted.lo) = N3.frac (37907716345293421322785994899721366840122106633923391163347103432947053522900584491204810374039131239043596355124834567020353267641133843741834758448925237352387267) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G023082P08AtanPositive.lo = N3.frac (37907716345268952121253646308514195711669673218699656296597193115847986600937643752065608780058398438890304699343007512666899081408325199794469255823209068818804029) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_34b9c68dfef2cf72
  have hBridge46 : q11EdgeS002G023082P08AtanPositive.hi = N3.frac (37907716345293421322785994899721366840122106633923391163347103432947053522900584491204810374039131239043596355124834567020353267641133843741834758448925237352387267) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9ecea262ede99478
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (37907716345268952121253646308514195711669673218699656296597193115847986600937643752065608780058398438890304699343007512666899081408325199794469255823209068818804029 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (37907716345268952121253646308514195711669673218699656296597193115847986600937643752065608780058398438890304699343007512666899081408325199794469255823209068818804029 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082P08AtanShifted.hi) = q11EdgeS002G023082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (37907716345293421322785994899721366840122106633923391163347103432947053522900584491204810374039131239043596355124834567020353267641133843741834758448925237352387267 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (37907716345293421322785994899721366840122106633923391163347103432947053522900584491204810374039131239043596355124834567020353267641133843741834758448925237352387267 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082P08AtanShifted.lo) = q11EdgeS002G023082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G023082P08AtanValue_exact : atanI q11EdgeS002G023082P08AtanArgument = q11EdgeS002G023082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G023082P08AtanArgument q11EdgeS002G023082P08AtanMagnitude q11EdgeS002G023082P08AtanPositive q11EdgeS002G023082P08AtanValue
    q11EdgeS002G023082P08AtanMagnitude_exact q11EdgeS002G023082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P08AtanArgument = N3.frac (5737695497983943351959) (910855274550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt7 : (0 : Int) * 910855274550000000000 ≤ (5737695497983943351959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5737695497983943351959 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G023082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082P08AtanPositive.lo = N3.frac (37907716345268952121253646308514195711669673218699656296597193115847986600937643752065608780058398438890304699343007512666899081408325199794469255823209068818804029) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_34b9c68dfef2cf72
  have hBridge10 : q11EdgeS002G023082P08AtanPositive.hi = N3.frac (37907716345293421322785994899721366840122106633923391163347103432947053522900584491204810374039131239043596355124834567020353267641133843741834758448925237352387267) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9ecea262ede99478
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1554006591030 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (37907716345268952121253646308514195711669673218699656296597193115847986600937643752065608780058398438890304699343007512666899081408325199794469255823209068818804029 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26594494485319304998530847704636910444304823698721288189677271434134235164922817019765080495531216485010025476643510760132916123917249018936450136928423523337109504 rfl
  have hInt13 : (37907716345268952121253646308514195711669673218699656296597193115847986600937643752065608780058398438890304699343007512666899081408325199794469255823209068818804029 : Int) * 1099511627776 < ((1554006591030 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 226482429846380667092635422200472109262224056776382077513800123163446638806496326777123104874475775902756069446379019592245250074438910526333863071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS002G023082P08AtanPositive.lo) = N3.frac (1554006591030) 1099511627776 := root129_rdn_cert (1554006591030 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1554006591032 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (37907716345293421322785994899721366840122106633923391163347103432947053522900584491204810374039131239043596355124834567020353267641133843741834758448925237352387267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26677689177365212371364492866725380051641398513663969378097597495067490599961641323992241572985734997252190382035260533484636152816614948303252679050480458705928191 rfl
  have hInt17 : (37907716345293421322785994899721366840122106633923391163347103432947053522900584491204810374039131239043596355124834567020353267641133843741834758448925237352387267 : Int) * 1099511627776 ≤ (1554006591032 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 143287737800473294258990260112002501925649241833700889093474062230191203767672022549962027419957263660591164054629246240525221175072981159531320949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS002G023082P08AtanPositive.hi) = N3.frac (1554006591032) 1099511627776 := root129_rup_cert (1554006591032 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G023082P08AtanValue.lo = N3.frac (777003295515) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G023082P08AtanValue.hi = N3.frac (194250823879) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1554006591030 : Int) * 549755813888 = (777003295515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G023082P08AtanPositive.lo) = q11EdgeS002G023082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1554006591032 : Int) * 137438953472 = (194250823879 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G023082P08AtanPositive.hi) = q11EdgeS002G023082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G023082P08 : EV := ⟨⟨((-396121264263 : Rat) / 549755813888), ((-792242528497 : Rat) / 1099511627776)⟩, ⟨((316122523603 : Rat) / 2199023255552), ((316122523651 : Rat) / 2199023255552)⟩, ⟨((777003295515 : Rat) / 549755813888), ((194250823879 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G023082P08AtU_exact : edge q11EdgeS002G023082P08U q11EdgeS002G023082Y = q11EdgeS002G023082P08 := by
  refine q11Edge082_exact q11EdgeS002G023082P08U q11EdgeS002G023082Y q11EdgeS002G023082P08LogArgument q11EdgeS002G023082P08AtanArgument q11EdgeS002G023082P08LogValue q11EdgeS002G023082P08AtanValue q11EdgeS002G023082P08
    q11EdgeS002G023082P08LogArgument_exact q11EdgeS002G023082P08AtanArgument_exact q11EdgeS002G023082P08LogValue_exact q11EdgeS002G023082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P08U = N3.frac (5737695497983943351959) (5031641552646805205000) := rfl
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
  have hInt18 : (0 : Int) * 5031641552646805205000 ≤ (5737695497983943351959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5737695497983943351959 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G023082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006328310529361041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006328310529361040 rfl
  have hInt22 : (0 : Int) * 1006328310529361041 ≤ (182171054910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182171054910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G023082P08LogValue.lo = N3.frac (316122523603) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G023082P08LogValue.hi = N3.frac (316122523651) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (316122523603 : Int) * (2199023255552 : Int) = (316122523603 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P08LogValue.lo) = N3.frac (316122523603) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (316122523651 : Int) * (2199023255552 : Int) = (316122523651 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P08LogValue.hi) = N3.frac (316122523651) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G023082P08AtanValue.lo = N3.frac (777003295515) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G023082P08AtanValue.hi = N3.frac (194250823879) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((316122523603 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1882900731949 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1882900731949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5737695497983943351959 : Int) * (-1882900731949 : Int) * (11064696787872097584311078748160000 : Int) = (-10803511052854448991252953623038091 : Int) * 5031641552646805205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10803511052854448991252953623038091) (11064696787872097584311078748160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4322147182762538118871515136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (182171054910000000 : Int) * (777003295515 : Int) * (4322147182762538118871515136 : Int) = (1105839921972765794755078125 : Int) * 1006328310529361041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G023082Y * q11EdgeS002G023082P08AtanValue.lo) = N3.frac (1105839921972765794755078125) (4322147182762538118871515136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4322147182762538118871515136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10803511052854448991252953623038091 : Int) * 4322147182762538118871515136 + (1105839921972765794755078125 : Int) * 11064696787872097584311078748160000) * (11064696787872097584311078748160000 : Int) = (-7972560852604168556679953623038091 : Int) * 11064696787872097584311078748160000 * 4322147182762538118871515136 := rfl
  have hBridge57 : ((q11EdgeS002G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P08AtanValue.lo)) = N3.frac (-7972560852604168556679953623038091) (11064696787872097584311078748160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((316122523651 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1882900731901 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1882900731901) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5737695497983943351959 : Int) * (-1882900731901 : Int) * (11064696787872097584311078748160000 : Int) = (-10803511052579039607349724342144059 : Int) * 5031641552646805205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10803511052579039607349724342144059) (11064696787872097584311078748160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1080536795690634529717878784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (182171054910000000 : Int) * (194250823879 : Int) * (1080536795690634529717878784 : Int) = (276459980493547251530390625 : Int) * 1006328310529361041 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G023082Y * q11EdgeS002G023082P08AtanValue.hi) = N3.frac (276459980493547251530390625) (1080536795690634529717878784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1080536795690634529717878784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10803511052579039607349724342144059 : Int) * 1080536795690634529717878784 + (276459980493547251530390625 : Int) * 11064696787872097584311078748160000) * (11064696787872097584311078748160000 : Int) = (-7972560852325115751678524342144059 : Int) * 11064696787872097584311078748160000 * 1080536795690634529717878784 := rfl
  have hBridge77 : ((q11EdgeS002G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P08AtanValue.hi)) = N3.frac (-7972560852325115751678524342144059) (11064696787872097584311078748160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11064696787872097584311078748160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-792242528526 : Int) * 11064696787872097584311078748160000 ≤ (-7972560852604168556679953623038091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7277062919773168862181040150544384 rfl
  have hInt80 : (-7972560852604168556679953623038091 : Int) * 1099511627776 < ((-792242528526 : Int)+1) * 11064696787872097584311078748160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3787633868098928722130038597615615 rfl
  have hBridge81 : (rdn ((q11EdgeS002G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P08AtanValue.lo))) = N3.frac (-792242528526) 1099511627776 := root129_rdn_cert (-792242528526 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11064696787872097584311078748160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-792242528497 : Int)-1) * 11064696787872097584311078748160000 < (-7972560852325115751678524342144059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4287356721934659143817096085897215 rfl
  have hInt84 : (-7972560852325115751678524342144059 : Int) * 1099511627776 ≤ (-792242528497 : Int) * 11064696787872097584311078748160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6777340065937438440493982662262784 rfl
  have hBridge85 : (rup ((q11EdgeS002G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P08AtanValue.hi))) = N3.frac (-792242528497) 1099511627776 := root129_rup_cert (-792242528497 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G023082P08.g.lo = N3.frac (-396121264263) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-792242528526 : Int) * 549755813888 = (-396121264263 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P08AtanValue.lo))) = q11EdgeS002G023082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G023082P08.g.hi = N3.frac (-792242528497) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-792242528497 : Int) * 1099511627776 = (-792242528497 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P08AtanValue.hi))) = q11EdgeS002G023082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G023082P08.l.lo = N3.frac (316122523603) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (316122523603 : Int) * 2199023255552 = (316122523603 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P08LogValue.lo) = q11EdgeS002G023082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G023082P08.l.hi = N3.frac (316122523651) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (316122523651 : Int) * 2199023255552 = (316122523651 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P08LogValue.hi) = q11EdgeS002G023082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G023082P08.a.lo = N3.frac (777003295515) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (777003295515 : Int) * 549755813888 = (777003295515 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G023082P08AtanValue.lo = q11EdgeS002G023082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G023082P08.a.hi = N3.frac (194250823879) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (194250823879 : Int) * 137438953472 = (194250823879 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G023082P08AtanValue.hi = q11EdgeS002G023082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G023082P08_exact : edge (q11EdgeS002G023082X - pinnedEdge 8) q11EdgeS002G023082Y = q11EdgeS002G023082P08 := by
  rw [q11EdgeS002G023082P08U_exact]
  exact q11EdgeS002G023082P08AtU_exact

end Li2Lean.P0.Q11Data
end
