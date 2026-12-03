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
def q11EdgeS002G023082P00U : Rat := ((10769337050630748556959 : Rat) / 5031641552646805205000)
def q11EdgeS002G023082P00LogArgument : Rat := ((116808277841263745985485531804005860867327681 : Rat) / 25317416714321952595474113293215092025000000)
def q11EdgeS002G023082P00AtanArgument : Rat := ((3589779016876916185653 : Rat) / 303618424850000000000)
theorem q11EdgeS002G023082P00U_exact : q11EdgeS002G023082X - pinnedEdge 0 = q11EdgeS002G023082P00U := by
  have hBridge1 : q11EdgeS002G023082X = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027247438792449858209 : Int) * 32 - (8 : Int) * 5031641552646805205000) * (5031641552646805205000 : Int) = (10769337050630748556959 : Int) * 5031641552646805205000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G023082X - pinnedEdge 0) = N3.frac (10769337050630748556959) (5031641552646805205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G023082P00U = N3.frac (10769337050630748556959) (5031641552646805205000) := rfl
  have hInt9 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10769337050630748556959 : Int) * 5031641552646805205000 = (10769337050630748556959 : Int) * 5031641552646805205000 := rfl
  have hBridge12 : (q11EdgeS002G023082X - pinnedEdge 0) = q11EdgeS002G023082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G023082P00LogArgument_exact : q11EdgeS002G023082P00U ^ 2 + q11EdgeS002G023082Y ^ 2 = q11EdgeS002G023082P00LogArgument := by
  have hBridge1 : q11EdgeS002G023082P00U = N3.frac (10769337050630748556959) (5031641552646805205000) := rfl
  have hInt2 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10769337050630748556959 : Int) * (10769337050630748556959 : Int) * (25317416714321952595474113293215092025000000 : Int) = (115978620510088190107783031804005860867327681 : Int) * 5031641552646805205000 * 5031641552646805205000 := rfl
  have hBridge6 : (q11EdgeS002G023082P00U * q11EdgeS002G023082P00U) = N3.frac (115978620510088190107783031804005860867327681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P00U ^ 2) = (q11EdgeS002G023082P00U * q11EdgeS002G023082P00U) := pow_two q11EdgeS002G023082P00U
  have hBridge8 : (q11EdgeS002G023082P00U ^ 2) = N3.frac (115978620510088190107783031804005860867327681) (25317416714321952595474113293215092025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((115978620510088190107783031804005860867327681 : Int) * 1012696668572878103818964531728603681 + (33186293247022235108100000000000000 : Int) * 25317416714321952595474113293215092025000000) * (25317416714321952595474113293215092025000000 : Int) = (116808277841263745985485531804005860867327681 : Int) * 25317416714321952595474113293215092025000000 * 1012696668572878103818964531728603681 := rfl
  have hBridge21 : ((q11EdgeS002G023082P00U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = N3.frac (116808277841263745985485531804005860867327681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G023082P00LogArgument = N3.frac (116808277841263745985485531804005860867327681) (25317416714321952595474113293215092025000000) := rfl
  have hInt23 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116808277841263745985485531804005860867327681 : Int) * 25317416714321952595474113293215092025000000 = (116808277841263745985485531804005860867327681 : Int) * 25317416714321952595474113293215092025000000 := rfl
  have hBridge26 : ((q11EdgeS002G023082P00U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = q11EdgeS002G023082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G023082P00AtanArgument_exact : q11EdgeS002G023082P00U / q11EdgeS002G023082Y = q11EdgeS002G023082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G023082P00U = N3.frac (10769337050630748556959) (5031641552646805205000) := rfl
  have hBridge2 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (182171054910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10769337050630748556959 : Int) * 1006328310529361041 * (303618424850000000000 : Int) = (3589779016876916185653 : Int) * 5031641552646805205000 * (182171054910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G023082P00U / q11EdgeS002G023082Y) = N3.frac (3589779016876916185653) (303618424850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G023082P00AtanArgument = N3.frac (3589779016876916185653) (303618424850000000000) := rfl
  have hInt10 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589779016876916185653 : Int) * 303618424850000000000 = (3589779016876916185653 : Int) * 303618424850000000000 := rfl
  have hBridge13 : (q11EdgeS002G023082P00U / q11EdgeS002G023082Y) = q11EdgeS002G023082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G023082P00LogK : Int := 2
def q11EdgeS002G023082P00LogDown : Rat := ((79263652985 : Rat) / 68719476736)
def q11EdgeS002G023082P00LogUp : Rat := ((1268218447761 : Rat) / 1099511627776)
def q11EdgeS002G023082P00LogY : Rat := ((10544176249 : Rat) / 147983129721)
theorem q11EdgeS002G023082P00LogK_exact : logRed q11EdgeS002G023082P00LogArgument = q11EdgeS002G023082P00LogK := by
  have hBridge1 : q11EdgeS002G023082P00LogArgument = N3.frac (116808277841263745985485531804005860867327681) (25317416714321952595474113293215092025000000) := rfl
  have hInt2 : (25317416714321952595474113293215092025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7144156590126806309150994606412986820017279 : Int) * 116808277841263745985485531804005860867327681 + (32961365582332745506746961967911239017957719 : Int) * 25317416714321952595474113293215092025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G023082P00LogArgument.num = (116808277841263745985485531804005860867327681 : Int) ∧ q11EdgeS002G023082P00LogArgument.den = (25317416714321952595474113293215092025000000 : Nat) := N3.canonical hInt2 (-7144156590126806309150994606412986820017279) (32961365582332745506746961967911239017957719) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116808277841263745985485531804005860867327681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116808277841263745985485531804005860867327681 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116808277841263745985485531804005860867327681 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25317416714321952595474113293215092025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25317416714321952595474113293215092025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25317416714321952595474113293215092025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101269666857287810381896453172860368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116808277841263745985485531804005860867327681 : Int) * 1 * (101269666857287810381896453172860368100000000 : Int) = (116808277841263745985485531804005860867327681 : Int) * 25317416714321952595474113293215092025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G023082P00LogArgument / pow2z (2 : Int)) = N3.frac (116808277841263745985485531804005860867327681) (101269666857287810381896453172860368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101269666857287810381896453172860368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101269666857287810381896453172860368099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116808277841263745985485531804005860867327681 : Int) * 3 ≤ (4 : Int) * 101269666857287810381896453172860368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54653833905360003571129217279423889798016957 rfl
  have hBridge42 : (q11EdgeS002G023082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101269666857287810381896453172860368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101269666857287810381896453172860368099999999 rfl
  have hInt45 : (2 : Int) * 101269666857287810381896453172860368100000000 ≤ (116808277841263745985485531804005860867327681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147885499809215617192663689066296846401983043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G023082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G023082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G023082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116808277841263745985485531804005860867327681 : Int) - (Nat.log2 25317416714321952595474113293215092025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G023082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G023082P00LogDown_exact : rdn (q11EdgeS002G023082P00LogArgument / pow2z q11EdgeS002G023082P00LogK) = q11EdgeS002G023082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G023082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G023082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P00LogArgument = N3.frac (116808277841263745985485531804005860867327681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101269666857287810381896453172860368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116808277841263745985485531804005860867327681 : Int) * 1 * (101269666857287810381896453172860368100000000 : Int) = (116808277841263745985485531804005860867327681 : Int) * 25317416714321952595474113293215092025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P00LogArgument / pow2z q11EdgeS002G023082P00LogK) = N3.frac (116808277841263745985485531804005860867327681) (101269666857287810381896453172860368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101269666857287810381896453172860368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1268218447760 : Int) * 101269666857287810381896453172860368100000000 ≤ (116808277841263745985485531804005860867327681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37308363338649695584998888675417255493267456 rfl
  have hInt18 : (116808277841263745985485531804005860867327681 : Int) * 1099511627776 < ((1268218447760 : Int)+1) * 101269666857287810381896453172860368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63961303518638114796897564497443112606732543 rfl
  have hBridge19 : (rdn (q11EdgeS002G023082P00LogArgument / pow2z q11EdgeS002G023082P00LogK)) = N3.frac (1268218447760) 1099511627776 := root129_rdn_cert (1268218447760 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082P00LogDown = N3.frac (79263652985) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1268218447760 : Int) * 68719476736 = (79263652985 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G023082P00LogArgument / pow2z q11EdgeS002G023082P00LogK)) = q11EdgeS002G023082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082P00LogUp_exact : rup (q11EdgeS002G023082P00LogArgument / pow2z q11EdgeS002G023082P00LogK) = q11EdgeS002G023082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G023082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G023082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P00LogArgument = N3.frac (116808277841263745985485531804005860867327681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101269666857287810381896453172860368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116808277841263745985485531804005860867327681 : Int) * 1 * (101269666857287810381896453172860368100000000 : Int) = (116808277841263745985485531804005860867327681 : Int) * 25317416714321952595474113293215092025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P00LogArgument / pow2z q11EdgeS002G023082P00LogK) = N3.frac (116808277841263745985485531804005860867327681) (101269666857287810381896453172860368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101269666857287810381896453172860368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1268218447761 : Int)-1) * 101269666857287810381896453172860368100000000 < (116808277841263745985485531804005860867327681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37308363338649695584998888675417255493267455 rfl
  have hInt18 : (116808277841263745985485531804005860867327681 : Int) * 1099511627776 ≤ (1268218447761 : Int) * 101269666857287810381896453172860368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63961303518638114796897564497443112606732544 rfl
  have hBridge19 : (rup (q11EdgeS002G023082P00LogArgument / pow2z q11EdgeS002G023082P00LogK)) = N3.frac (1268218447761) 1099511627776 := root129_rup_cert (1268218447761 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082P00LogUp = N3.frac (1268218447761) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1268218447761 : Int) * 1099511627776 = (1268218447761 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G023082P00LogArgument / pow2z q11EdgeS002G023082P00LogK)) = q11EdgeS002G023082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082P00LogY_exact : logCoordinate q11EdgeS002G023082P00LogDown = q11EdgeS002G023082P00LogY := by
  have hBridge1 : q11EdgeS002G023082P00LogDown = N3.frac (79263652985) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((79263652985 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (10544176249 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G023082P00LogDown - (1 : Rat)) = N3.frac (10544176249) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((79263652985 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (147983129721 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G023082P00LogDown + (1 : Rat)) = N3.frac (147983129721) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10544176249 : Int) * 68719476736 * (147983129721 : Int) = (10544176249 : Int) * 68719476736 * (147983129721 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G023082P00LogDown - (1 : Rat)) / (q11EdgeS002G023082P00LogDown + (1 : Rat))) = N3.frac (10544176249) (147983129721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G023082P00LogDown = ((q11EdgeS002G023082P00LogDown - (1 : Rat)) / (q11EdgeS002G023082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G023082P00LogDown = N3.frac (10544176249) (147983129721) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G023082P00LogY = N3.frac (10544176249) (147983129721) := rfl
  have hInt23 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10544176249 : Int) * 147983129721 = (10544176249 : Int) * 147983129721 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G023082P00LogDown = q11EdgeS002G023082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G023082P00LogH0 : Rat := ((277473397835782327132340347300354104578469802546322489548041849754237442857451832984534194512464146274268071383636 : Rat) / 277003189707553836822460193001601992625989509397431049828780474772522702839312302068834135980534761199246872186055)
def q11EdgeS002G023082P00LogH1 : Rat := ((4229264226983365480643949491556353495641512815513468509207526022473250439145163242541687581 : Rat) / 12649121201234929609848914973897063880325394648203642885207669982495947213941054632125652855)
def q11EdgeS002G023082P00LogH2 : Rat := ((115942916866799639681760555868241470169280134504144825419514159643296 : Rat) / 577611641701495556930960094364392939840253428143938869174127878287655)
def q11EdgeS002G023082P00LogH3 : Rat := ((756592624678729123429733596732349457863167153 : Rat) / 5275231430251837315278146091612044799128354091)
def q11EdgeS002G023082P00LogH4 : Rat := ((26876632264130581145140 : Rat) / 240889073502245448916251)
def q11EdgeS002G023082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082P00LogP1 : Rat := ((111179652769975710001 : Rat) / 21899006682022313537841)
def q11EdgeS002G023082P00LogP2 : Rat := ((12360915190052367565590793295544051420001 : Rat) / 479566493659257937752558735601094981738941281)
def q11EdgeS002G023082P00LogP3 : Rat := ((1374282258749140537441189141689315792311178641339322227130001 : Rat) / 10502029849118101035108365352079871633459153238980706712256870514321)
def q11EdgeS002G023082P00LogP4 : Rat := ((152792224335667358173951858704007155061223832794640290222569631334195104502840001 : Rat) / 229984021840635083815434817707219343278643539058248052458321272409017222071655538765920961)
def q11EdgeS002G023082P00LogP5 : Rat := ((16987386447591729485026867773613239774828445346264216212159959649027857619937076822292273890878550001 : Rat) / 5036421631046433396772003509120036229563445625407837269614190450409503687987496401251529745100632021804488585201)
def q11EdgeS002G023082P00LogP6 : Rat := ((1888651726712639663269233456529423393306985342096060631981516653010599129033887903338709592665537656841745986681354260001 : Rat) / 110292630951767563992825647608774079598842116410769552249322675923511817257627620117946141108764674736646105261880976106231535066091041)
theorem q11EdgeS002G023082P00LogH6_exact : hsum (q11EdgeS002G023082P00LogY ^ 2) 6 0 = q11EdgeS002G023082P00LogH6 := by
  have hBridge1 : q11EdgeS002G023082P00LogY = N3.frac (10544176249) (147983129721) := rfl
  have hInt2 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10544176249 : Int) * (10544176249 : Int) * (21899006682022313537841 : Int) = (111179652769975710001 : Int) * 147983129721 * 147983129721 := rfl
  have hBridge6 : (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) = N3.frac (111179652769975710001) (21899006682022313537841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P00LogY ^ 2) = (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) := pow_two q11EdgeS002G023082P00LogY
  have hBridge8 : (q11EdgeS002G023082P00LogY ^ 2) = N3.frac (111179652769975710001) (21899006682022313537841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G023082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G023082P00LogH5_exact : hsum (q11EdgeS002G023082P00LogY ^ 2) 5 1 = q11EdgeS002G023082P00LogH5 := by
  have hBridge1 : q11EdgeS002G023082P00LogY = N3.frac (10544176249) (147983129721) := rfl
  have hInt2 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10544176249 : Int) * (10544176249 : Int) * (21899006682022313537841 : Int) = (111179652769975710001 : Int) * 147983129721 * 147983129721 := rfl
  have hBridge6 : (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) = N3.frac (111179652769975710001) (21899006682022313537841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P00LogY ^ 2) = (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) := pow_two q11EdgeS002G023082P00LogY
  have hBridge8 : (q11EdgeS002G023082P00LogY ^ 2) = N3.frac (111179652769975710001) (21899006682022313537841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111179652769975710001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 21899006682022313537841 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G023082P00LogY ^ 2) * q11EdgeS002G023082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082P00LogY ^ 2) * q11EdgeS002G023082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082P00LogY ^ 2) * q11EdgeS002G023082P00LogH6)) = q11EdgeS002G023082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P00LogY ^ 2) 5 0 q11EdgeS002G023082P00LogH6 q11EdgeS002G023082P00LogH5 q11EdgeS002G023082P00LogH6_exact hBridge32
theorem q11EdgeS002G023082P00LogH4_exact : hsum (q11EdgeS002G023082P00LogY ^ 2) 4 2 = q11EdgeS002G023082P00LogH4 := by
  have hBridge1 : q11EdgeS002G023082P00LogY = N3.frac (10544176249) (147983129721) := rfl
  have hInt2 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10544176249 : Int) * (10544176249 : Int) * (21899006682022313537841 : Int) = (111179652769975710001 : Int) * 147983129721 * 147983129721 := rfl
  have hBridge6 : (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) = N3.frac (111179652769975710001) (21899006682022313537841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P00LogY ^ 2) = (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) := pow_two q11EdgeS002G023082P00LogY
  have hBridge8 : (q11EdgeS002G023082P00LogY ^ 2) = N3.frac (111179652769975710001) (21899006682022313537841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P00LogH4 = N3.frac (26876632264130581145140) (240889073502245448916251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (240889073502245448916251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111179652769975710001 : Int) * (1 : Int) * (240889073502245448916251 : Int) = (111179652769975710001 : Int) * 21899006682022313537841 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G023082P00LogY ^ 2) * q11EdgeS002G023082P00LogH5) = N3.frac (111179652769975710001) (240889073502245448916251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (240889073502245448916251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (240889073502245448916251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 240889073502245448916251 + (111179652769975710001 : Int) * 9) * (240889073502245448916251 : Int) = (26876632264130581145140 : Int) * 9 * 240889073502245448916251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082P00LogY ^ 2) * q11EdgeS002G023082P00LogH5)) = N3.frac (26876632264130581145140) (240889073502245448916251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (240889073502245448916251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (240889073502245448916251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26876632264130581145140 : Int) * 240889073502245448916251 = (26876632264130581145140 : Int) * 240889073502245448916251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082P00LogY ^ 2) * q11EdgeS002G023082P00LogH5)) = q11EdgeS002G023082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P00LogY ^ 2) 4 1 q11EdgeS002G023082P00LogH5 q11EdgeS002G023082P00LogH4 q11EdgeS002G023082P00LogH5_exact hBridge32
theorem q11EdgeS002G023082P00LogH3_exact : hsum (q11EdgeS002G023082P00LogY ^ 2) 3 3 = q11EdgeS002G023082P00LogH3 := by
  have hBridge1 : q11EdgeS002G023082P00LogY = N3.frac (10544176249) (147983129721) := rfl
  have hInt2 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10544176249 : Int) * (10544176249 : Int) * (21899006682022313537841 : Int) = (111179652769975710001 : Int) * 147983129721 * 147983129721 := rfl
  have hBridge6 : (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) = N3.frac (111179652769975710001) (21899006682022313537841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P00LogY ^ 2) = (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) := pow_two q11EdgeS002G023082P00LogY
  have hBridge8 : (q11EdgeS002G023082P00LogY ^ 2) = N3.frac (111179652769975710001) (21899006682022313537841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P00LogH3 = N3.frac (756592624678729123429733596732349457863167153) (5275231430251837315278146091612044799128354091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P00LogH4 = N3.frac (26876632264130581145140) (240889073502245448916251) := rfl
  have hInt19 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (240889073502245448916251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5275231430251837315278146091612044799128354091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111179652769975710001 : Int) * (26876632264130581145140 : Int) * (5275231430251837315278146091612044799128354091 : Int) = (2988134642752364104284155073485915130545140 : Int) * 21899006682022313537841 * 240889073502245448916251 := rfl
  have hBridge23 : ((q11EdgeS002G023082P00LogY ^ 2) * q11EdgeS002G023082P00LogH4) = N3.frac (2988134642752364104284155073485915130545140) (5275231430251837315278146091612044799128354091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5275231430251837315278146091612044799128354091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5275231430251837315278146091612044799128354091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5275231430251837315278146091612044799128354091 + (2988134642752364104284155073485915130545140 : Int) * 7) * (5275231430251837315278146091612044799128354091 : Int) = (756592624678729123429733596732349457863167153 : Int) * 7 * 5275231430251837315278146091612044799128354091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082P00LogY ^ 2) * q11EdgeS002G023082P00LogH4)) = N3.frac (756592624678729123429733596732349457863167153) (5275231430251837315278146091612044799128354091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5275231430251837315278146091612044799128354091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5275231430251837315278146091612044799128354091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (756592624678729123429733596732349457863167153 : Int) * 5275231430251837315278146091612044799128354091 = (756592624678729123429733596732349457863167153 : Int) * 5275231430251837315278146091612044799128354091 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082P00LogY ^ 2) * q11EdgeS002G023082P00LogH4)) = q11EdgeS002G023082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P00LogY ^ 2) 3 2 q11EdgeS002G023082P00LogH4 q11EdgeS002G023082P00LogH3 q11EdgeS002G023082P00LogH4_exact hBridge32
theorem q11EdgeS002G023082P00LogH2_exact : hsum (q11EdgeS002G023082P00LogY ^ 2) 2 4 = q11EdgeS002G023082P00LogH2 := by
  have hBridge1 : q11EdgeS002G023082P00LogY = N3.frac (10544176249) (147983129721) := rfl
  have hInt2 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10544176249 : Int) * (10544176249 : Int) * (21899006682022313537841 : Int) = (111179652769975710001 : Int) * 147983129721 * 147983129721 := rfl
  have hBridge6 : (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) = N3.frac (111179652769975710001) (21899006682022313537841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P00LogY ^ 2) = (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) := pow_two q11EdgeS002G023082P00LogY
  have hBridge8 : (q11EdgeS002G023082P00LogY ^ 2) = N3.frac (111179652769975710001) (21899006682022313537841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P00LogH2 = N3.frac (115942916866799639681760555868241470169280134504144825419514159643296) (577611641701495556930960094364392939840253428143938869174127878287655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P00LogH3 = N3.frac (756592624678729123429733596732349457863167153) (5275231430251837315278146091612044799128354091) := rfl
  have hInt19 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5275231430251837315278146091612044799128354091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (115522328340299111386192018872878587968050685628787773834825575657531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111179652769975710001 : Int) * (756592624678729123429733596732349457863167153 : Int) * (115522328340299111386192018872878587968050685628787773834825575657531 : Int) = (84117705300105659113707399072576440245889775071410316937716797153 : Int) * 21899006682022313537841 * 5275231430251837315278146091612044799128354091 := rfl
  have hBridge23 : ((q11EdgeS002G023082P00LogY ^ 2) * q11EdgeS002G023082P00LogH3) = N3.frac (84117705300105659113707399072576440245889775071410316937716797153) (115522328340299111386192018872878587968050685628787773834825575657531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115522328340299111386192018872878587968050685628787773834825575657531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (577611641701495556930960094364392939840253428143938869174127878287655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 115522328340299111386192018872878587968050685628787773834825575657531 + (84117705300105659113707399072576440245889775071410316937716797153 : Int) * 5) * (577611641701495556930960094364392939840253428143938869174127878287655 : Int) = (115942916866799639681760555868241470169280134504144825419514159643296 : Int) * 5 * 115522328340299111386192018872878587968050685628787773834825575657531 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082P00LogY ^ 2) * q11EdgeS002G023082P00LogH3)) = N3.frac (115942916866799639681760555868241470169280134504144825419514159643296) (577611641701495556930960094364392939840253428143938869174127878287655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (577611641701495556930960094364392939840253428143938869174127878287655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (577611641701495556930960094364392939840253428143938869174127878287655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115942916866799639681760555868241470169280134504144825419514159643296 : Int) * 577611641701495556930960094364392939840253428143938869174127878287655 = (115942916866799639681760555868241470169280134504144825419514159643296 : Int) * 577611641701495556930960094364392939840253428143938869174127878287655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082P00LogY ^ 2) * q11EdgeS002G023082P00LogH3)) = q11EdgeS002G023082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P00LogY ^ 2) 2 3 q11EdgeS002G023082P00LogH3 q11EdgeS002G023082P00LogH2 q11EdgeS002G023082P00LogH3_exact hBridge32
theorem q11EdgeS002G023082P00LogH1_exact : hsum (q11EdgeS002G023082P00LogY ^ 2) 1 5 = q11EdgeS002G023082P00LogH1 := by
  have hBridge1 : q11EdgeS002G023082P00LogY = N3.frac (10544176249) (147983129721) := rfl
  have hInt2 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10544176249 : Int) * (10544176249 : Int) * (21899006682022313537841 : Int) = (111179652769975710001 : Int) * 147983129721 * 147983129721 := rfl
  have hBridge6 : (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) = N3.frac (111179652769975710001) (21899006682022313537841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P00LogY ^ 2) = (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) := pow_two q11EdgeS002G023082P00LogY
  have hBridge8 : (q11EdgeS002G023082P00LogY ^ 2) = N3.frac (111179652769975710001) (21899006682022313537841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P00LogH1 = N3.frac (4229264226983365480643949491556353495641512815513468509207526022473250439145163242541687581) (12649121201234929609848914973897063880325394648203642885207669982495947213941054632125652855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P00LogH2 = N3.frac (115942916866799639681760555868241470169280134504144825419514159643296) (577611641701495556930960094364392939840253428143938869174127878287655) := rfl
  have hInt19 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (577611641701495556930960094364392939840253428143938869174127878287655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12649121201234929609848914973897063880325394648203642885207669982495947213941054632125652855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111179652769975710001 : Int) * (115942916866799639681760555868241470169280134504144825419514159643296 : Int) * (12649121201234929609848914973897063880325394648203642885207669982495947213941054632125652855 : Int) = (12890493238388944027644500257332202199714599445587547471636028307934701164811698499803296 : Int) * 21899006682022313537841 * 577611641701495556930960094364392939840253428143938869174127878287655 := rfl
  have hBridge23 : ((q11EdgeS002G023082P00LogY ^ 2) * q11EdgeS002G023082P00LogH2) = N3.frac (12890493238388944027644500257332202199714599445587547471636028307934701164811698499803296) (12649121201234929609848914973897063880325394648203642885207669982495947213941054632125652855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12649121201234929609848914973897063880325394648203642885207669982495947213941054632125652855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12649121201234929609848914973897063880325394648203642885207669982495947213941054632125652855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12649121201234929609848914973897063880325394648203642885207669982495947213941054632125652855 + (12890493238388944027644500257332202199714599445587547471636028307934701164811698499803296 : Int) * 3) * (12649121201234929609848914973897063880325394648203642885207669982495947213941054632125652855 : Int) = (4229264226983365480643949491556353495641512815513468509207526022473250439145163242541687581 : Int) * 3 * 12649121201234929609848914973897063880325394648203642885207669982495947213941054632125652855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082P00LogY ^ 2) * q11EdgeS002G023082P00LogH2)) = N3.frac (4229264226983365480643949491556353495641512815513468509207526022473250439145163242541687581) (12649121201234929609848914973897063880325394648203642885207669982495947213941054632125652855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12649121201234929609848914973897063880325394648203642885207669982495947213941054632125652855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12649121201234929609848914973897063880325394648203642885207669982495947213941054632125652855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4229264226983365480643949491556353495641512815513468509207526022473250439145163242541687581 : Int) * 12649121201234929609848914973897063880325394648203642885207669982495947213941054632125652855 = (4229264226983365480643949491556353495641512815513468509207526022473250439145163242541687581 : Int) * 12649121201234929609848914973897063880325394648203642885207669982495947213941054632125652855 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082P00LogY ^ 2) * q11EdgeS002G023082P00LogH2)) = q11EdgeS002G023082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P00LogY ^ 2) 1 4 q11EdgeS002G023082P00LogH2 q11EdgeS002G023082P00LogH1 q11EdgeS002G023082P00LogH2_exact hBridge32
theorem q11EdgeS002G023082P00LogH0_exact : hsum (q11EdgeS002G023082P00LogY ^ 2) 0 6 = q11EdgeS002G023082P00LogH0 := by
  have hBridge1 : q11EdgeS002G023082P00LogY = N3.frac (10544176249) (147983129721) := rfl
  have hInt2 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10544176249 : Int) * (10544176249 : Int) * (21899006682022313537841 : Int) = (111179652769975710001 : Int) * 147983129721 * 147983129721 := rfl
  have hBridge6 : (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) = N3.frac (111179652769975710001) (21899006682022313537841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P00LogY ^ 2) = (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) := pow_two q11EdgeS002G023082P00LogY
  have hBridge8 : (q11EdgeS002G023082P00LogY ^ 2) = N3.frac (111179652769975710001) (21899006682022313537841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P00LogH0 = N3.frac (277473397835782327132340347300354104578469802546322489548041849754237442857451832984534194512464146274268071383636) (277003189707553836822460193001601992625989509397431049828780474772522702839312302068834135980534761199246872186055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P00LogH1 = N3.frac (4229264226983365480643949491556353495641512815513468509207526022473250439145163242541687581) (12649121201234929609848914973897063880325394648203642885207669982495947213941054632125652855) := rfl
  have hInt19 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12649121201234929609848914973897063880325394648203642885207669982495947213941054632125652855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (277003189707553836822460193001601992625989509397431049828780474772522702839312302068834135980534761199246872186055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111179652769975710001 : Int) * (4229264226983365480643949491556353495641512815513468509207526022473250439145163242541687581 : Int) * (277003189707553836822460193001601992625989509397431049828780474772522702839312302068834135980534761199246872186055 : Int) = (470208128228490309880154298752111952480293148891439719261374981714740018139530915700058531929385075021199197581 : Int) * 21899006682022313537841 * 12649121201234929609848914973897063880325394648203642885207669982495947213941054632125652855 := rfl
  have hBridge23 : ((q11EdgeS002G023082P00LogY ^ 2) * q11EdgeS002G023082P00LogH1) = N3.frac (470208128228490309880154298752111952480293148891439719261374981714740018139530915700058531929385075021199197581) (277003189707553836822460193001601992625989509397431049828780474772522702839312302068834135980534761199246872186055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (277003189707553836822460193001601992625989509397431049828780474772522702839312302068834135980534761199246872186055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (277003189707553836822460193001601992625989509397431049828780474772522702839312302068834135980534761199246872186055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 277003189707553836822460193001601992625989509397431049828780474772522702839312302068834135980534761199246872186055 + (470208128228490309880154298752111952480293148891439719261374981714740018139530915700058531929385075021199197581 : Int) * 1) * (277003189707553836822460193001601992625989509397431049828780474772522702839312302068834135980534761199246872186055 : Int) = (277473397835782327132340347300354104578469802546322489548041849754237442857451832984534194512464146274268071383636 : Int) * 1 * 277003189707553836822460193001601992625989509397431049828780474772522702839312302068834135980534761199246872186055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082P00LogY ^ 2) * q11EdgeS002G023082P00LogH1)) = N3.frac (277473397835782327132340347300354104578469802546322489548041849754237442857451832984534194512464146274268071383636) (277003189707553836822460193001601992625989509397431049828780474772522702839312302068834135980534761199246872186055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (277003189707553836822460193001601992625989509397431049828780474772522702839312302068834135980534761199246872186055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (277003189707553836822460193001601992625989509397431049828780474772522702839312302068834135980534761199246872186055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (277473397835782327132340347300354104578469802546322489548041849754237442857451832984534194512464146274268071383636 : Int) * 277003189707553836822460193001601992625989509397431049828780474772522702839312302068834135980534761199246872186055 = (277473397835782327132340347300354104578469802546322489548041849754237442857451832984534194512464146274268071383636 : Int) * 277003189707553836822460193001601992625989509397431049828780474772522702839312302068834135980534761199246872186055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082P00LogY ^ 2) * q11EdgeS002G023082P00LogH1)) = q11EdgeS002G023082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P00LogY ^ 2) 0 5 q11EdgeS002G023082P00LogH1 q11EdgeS002G023082P00LogH0 q11EdgeS002G023082P00LogH1_exact hBridge32
theorem q11EdgeS002G023082P00LogP0_exact : (q11EdgeS002G023082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G023082P00LogP0 := by
  have hBridge1 : q11EdgeS002G023082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G023082P00LogP1_exact : (q11EdgeS002G023082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G023082P00LogP1 := by
  have hBridge1 : q11EdgeS002G023082P00LogP1 = N3.frac (111179652769975710001) (21899006682022313537841) := rfl
  have hBridge2 : q11EdgeS002G023082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082P00LogY = N3.frac (10544176249) (147983129721) := rfl
  have hInt4 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10544176249 : Int) * (10544176249 : Int) * (21899006682022313537841 : Int) = (111179652769975710001 : Int) * 147983129721 * 147983129721 := rfl
  have hBridge8 : (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) = N3.frac (111179652769975710001) (21899006682022313537841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P00LogY ^ 2) = (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) := pow_two q11EdgeS002G023082P00LogY
  have hBridge10 : (q11EdgeS002G023082P00LogY ^ 2) = N3.frac (111179652769975710001) (21899006682022313537841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (111179652769975710001 : Int) * (21899006682022313537841 : Int) = (111179652769975710001 : Int) * 1 * 21899006682022313537841 := rfl
  have hBridge15 : (q11EdgeS002G023082P00LogP0 * (q11EdgeS002G023082P00LogY ^ 2)) = N3.frac (111179652769975710001) (21899006682022313537841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111179652769975710001 : Int) * 21899006682022313537841 = (111179652769975710001 : Int) * 21899006682022313537841 := rfl
  have hBridge19 : (q11EdgeS002G023082P00LogP0 * (q11EdgeS002G023082P00LogY ^ 2)) = q11EdgeS002G023082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P00LogY ^ 2) 0 q11EdgeS002G023082P00LogP0 q11EdgeS002G023082P00LogP1 q11EdgeS002G023082P00LogP0_exact hBridge19
theorem q11EdgeS002G023082P00LogP2_exact : (q11EdgeS002G023082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G023082P00LogP2 := by
  have hBridge1 : q11EdgeS002G023082P00LogP2 = N3.frac (12360915190052367565590793295544051420001) (479566493659257937752558735601094981738941281) := rfl
  have hBridge2 : q11EdgeS002G023082P00LogP1 = N3.frac (111179652769975710001) (21899006682022313537841) := rfl
  have hBridge3 : q11EdgeS002G023082P00LogY = N3.frac (10544176249) (147983129721) := rfl
  have hInt4 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10544176249 : Int) * (10544176249 : Int) * (21899006682022313537841 : Int) = (111179652769975710001 : Int) * 147983129721 * 147983129721 := rfl
  have hBridge8 : (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) = N3.frac (111179652769975710001) (21899006682022313537841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P00LogY ^ 2) = (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) := pow_two q11EdgeS002G023082P00LogY
  have hBridge10 : (q11EdgeS002G023082P00LogY ^ 2) = N3.frac (111179652769975710001) (21899006682022313537841) := hBridge9.trans hBridge8
  have hInt11 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (479566493659257937752558735601094981738941281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111179652769975710001 : Int) * (111179652769975710001 : Int) * (479566493659257937752558735601094981738941281 : Int) = (12360915190052367565590793295544051420001 : Int) * 21899006682022313537841 * 21899006682022313537841 := rfl
  have hBridge15 : (q11EdgeS002G023082P00LogP1 * (q11EdgeS002G023082P00LogY ^ 2)) = N3.frac (12360915190052367565590793295544051420001) (479566493659257937752558735601094981738941281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (479566493659257937752558735601094981738941281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (479566493659257937752558735601094981738941281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12360915190052367565590793295544051420001 : Int) * 479566493659257937752558735601094981738941281 = (12360915190052367565590793295544051420001 : Int) * 479566493659257937752558735601094981738941281 := rfl
  have hBridge19 : (q11EdgeS002G023082P00LogP1 * (q11EdgeS002G023082P00LogY ^ 2)) = q11EdgeS002G023082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P00LogY ^ 2) 1 q11EdgeS002G023082P00LogP1 q11EdgeS002G023082P00LogP2 q11EdgeS002G023082P00LogP1_exact hBridge19
theorem q11EdgeS002G023082P00LogP3_exact : (q11EdgeS002G023082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G023082P00LogP3 := by
  have hBridge1 : q11EdgeS002G023082P00LogP3 = N3.frac (1374282258749140537441189141689315792311178641339322227130001) (10502029849118101035108365352079871633459153238980706712256870514321) := rfl
  have hBridge2 : q11EdgeS002G023082P00LogP2 = N3.frac (12360915190052367565590793295544051420001) (479566493659257937752558735601094981738941281) := rfl
  have hBridge3 : q11EdgeS002G023082P00LogY = N3.frac (10544176249) (147983129721) := rfl
  have hInt4 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10544176249 : Int) * (10544176249 : Int) * (21899006682022313537841 : Int) = (111179652769975710001 : Int) * 147983129721 * 147983129721 := rfl
  have hBridge8 : (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) = N3.frac (111179652769975710001) (21899006682022313537841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P00LogY ^ 2) = (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) := pow_two q11EdgeS002G023082P00LogY
  have hBridge10 : (q11EdgeS002G023082P00LogY ^ 2) = N3.frac (111179652769975710001) (21899006682022313537841) := hBridge9.trans hBridge8
  have hInt11 : (479566493659257937752558735601094981738941281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10502029849118101035108365352079871633459153238980706712256870514321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12360915190052367565590793295544051420001 : Int) * (111179652769975710001 : Int) * (10502029849118101035108365352079871633459153238980706712256870514321 : Int) = (1374282258749140537441189141689315792311178641339322227130001 : Int) * 479566493659257937752558735601094981738941281 * 21899006682022313537841 := rfl
  have hBridge15 : (q11EdgeS002G023082P00LogP2 * (q11EdgeS002G023082P00LogY ^ 2)) = N3.frac (1374282258749140537441189141689315792311178641339322227130001) (10502029849118101035108365352079871633459153238980706712256870514321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10502029849118101035108365352079871633459153238980706712256870514321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10502029849118101035108365352079871633459153238980706712256870514321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1374282258749140537441189141689315792311178641339322227130001 : Int) * 10502029849118101035108365352079871633459153238980706712256870514321 = (1374282258749140537441189141689315792311178641339322227130001 : Int) * 10502029849118101035108365352079871633459153238980706712256870514321 := rfl
  have hBridge19 : (q11EdgeS002G023082P00LogP2 * (q11EdgeS002G023082P00LogY ^ 2)) = q11EdgeS002G023082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P00LogY ^ 2) 2 q11EdgeS002G023082P00LogP2 q11EdgeS002G023082P00LogP3 q11EdgeS002G023082P00LogP2_exact hBridge19
theorem q11EdgeS002G023082P00LogP4_exact : (q11EdgeS002G023082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G023082P00LogP4 := by
  have hBridge1 : q11EdgeS002G023082P00LogP4 = N3.frac (152792224335667358173951858704007155061223832794640290222569631334195104502840001) (229984021840635083815434817707219343278643539058248052458321272409017222071655538765920961) := rfl
  have hBridge2 : q11EdgeS002G023082P00LogP3 = N3.frac (1374282258749140537441189141689315792311178641339322227130001) (10502029849118101035108365352079871633459153238980706712256870514321) := rfl
  have hBridge3 : q11EdgeS002G023082P00LogY = N3.frac (10544176249) (147983129721) := rfl
  have hInt4 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10544176249 : Int) * (10544176249 : Int) * (21899006682022313537841 : Int) = (111179652769975710001 : Int) * 147983129721 * 147983129721 := rfl
  have hBridge8 : (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) = N3.frac (111179652769975710001) (21899006682022313537841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P00LogY ^ 2) = (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) := pow_two q11EdgeS002G023082P00LogY
  have hBridge10 : (q11EdgeS002G023082P00LogY ^ 2) = N3.frac (111179652769975710001) (21899006682022313537841) := hBridge9.trans hBridge8
  have hInt11 : (10502029849118101035108365352079871633459153238980706712256870514321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (229984021840635083815434817707219343278643539058248052458321272409017222071655538765920961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1374282258749140537441189141689315792311178641339322227130001 : Int) * (111179652769975710001 : Int) * (229984021840635083815434817707219343278643539058248052458321272409017222071655538765920961 : Int) = (152792224335667358173951858704007155061223832794640290222569631334195104502840001 : Int) * 10502029849118101035108365352079871633459153238980706712256870514321 * 21899006682022313537841 := rfl
  have hBridge15 : (q11EdgeS002G023082P00LogP3 * (q11EdgeS002G023082P00LogY ^ 2)) = N3.frac (152792224335667358173951858704007155061223832794640290222569631334195104502840001) (229984021840635083815434817707219343278643539058248052458321272409017222071655538765920961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (229984021840635083815434817707219343278643539058248052458321272409017222071655538765920961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229984021840635083815434817707219343278643539058248052458321272409017222071655538765920961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152792224335667358173951858704007155061223832794640290222569631334195104502840001 : Int) * 229984021840635083815434817707219343278643539058248052458321272409017222071655538765920961 = (152792224335667358173951858704007155061223832794640290222569631334195104502840001 : Int) * 229984021840635083815434817707219343278643539058248052458321272409017222071655538765920961 := rfl
  have hBridge19 : (q11EdgeS002G023082P00LogP3 * (q11EdgeS002G023082P00LogY ^ 2)) = q11EdgeS002G023082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P00LogY ^ 2) 3 q11EdgeS002G023082P00LogP3 q11EdgeS002G023082P00LogP4 q11EdgeS002G023082P00LogP3_exact hBridge19
theorem q11EdgeS002G023082P00LogP5_exact : (q11EdgeS002G023082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G023082P00LogP5 := by
  have hBridge1 : q11EdgeS002G023082P00LogP5 = N3.frac (16987386447591729485026867773613239774828445346264216212159959649027857619937076822292273890878550001) (5036421631046433396772003509120036229563445625407837269614190450409503687987496401251529745100632021804488585201) := rfl
  have hBridge2 : q11EdgeS002G023082P00LogP4 = N3.frac (152792224335667358173951858704007155061223832794640290222569631334195104502840001) (229984021840635083815434817707219343278643539058248052458321272409017222071655538765920961) := rfl
  have hBridge3 : q11EdgeS002G023082P00LogY = N3.frac (10544176249) (147983129721) := rfl
  have hInt4 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10544176249 : Int) * (10544176249 : Int) * (21899006682022313537841 : Int) = (111179652769975710001 : Int) * 147983129721 * 147983129721 := rfl
  have hBridge8 : (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) = N3.frac (111179652769975710001) (21899006682022313537841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P00LogY ^ 2) = (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) := pow_two q11EdgeS002G023082P00LogY
  have hBridge10 : (q11EdgeS002G023082P00LogY ^ 2) = N3.frac (111179652769975710001) (21899006682022313537841) := hBridge9.trans hBridge8
  have hInt11 : (229984021840635083815434817707219343278643539058248052458321272409017222071655538765920961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5036421631046433396772003509120036229563445625407837269614190450409503687987496401251529745100632021804488585201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152792224335667358173951858704007155061223832794640290222569631334195104502840001 : Int) * (111179652769975710001 : Int) * (5036421631046433396772003509120036229563445625407837269614190450409503687987496401251529745100632021804488585201 : Int) = (16987386447591729485026867773613239774828445346264216212159959649027857619937076822292273890878550001 : Int) * 229984021840635083815434817707219343278643539058248052458321272409017222071655538765920961 * 21899006682022313537841 := rfl
  have hBridge15 : (q11EdgeS002G023082P00LogP4 * (q11EdgeS002G023082P00LogY ^ 2)) = N3.frac (16987386447591729485026867773613239774828445346264216212159959649027857619937076822292273890878550001) (5036421631046433396772003509120036229563445625407837269614190450409503687987496401251529745100632021804488585201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5036421631046433396772003509120036229563445625407837269614190450409503687987496401251529745100632021804488585201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5036421631046433396772003509120036229563445625407837269614190450409503687987496401251529745100632021804488585201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16987386447591729485026867773613239774828445346264216212159959649027857619937076822292273890878550001 : Int) * 5036421631046433396772003509120036229563445625407837269614190450409503687987496401251529745100632021804488585201 = (16987386447591729485026867773613239774828445346264216212159959649027857619937076822292273890878550001 : Int) * 5036421631046433396772003509120036229563445625407837269614190450409503687987496401251529745100632021804488585201 := rfl
  have hBridge19 : (q11EdgeS002G023082P00LogP4 * (q11EdgeS002G023082P00LogY ^ 2)) = q11EdgeS002G023082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P00LogY ^ 2) 4 q11EdgeS002G023082P00LogP4 q11EdgeS002G023082P00LogP5 q11EdgeS002G023082P00LogP4_exact hBridge19
theorem q11EdgeS002G023082P00LogP6_exact : (q11EdgeS002G023082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G023082P00LogP6 := by
  have hBridge1 : q11EdgeS002G023082P00LogP6 = N3.frac (1888651726712639663269233456529423393306985342096060631981516653010599129033887903338709592665537656841745986681354260001) (110292630951767563992825647608774079598842116410769552249322675923511817257627620117946141108764674736646105261880976106231535066091041) := rfl
  have hBridge2 : q11EdgeS002G023082P00LogP5 = N3.frac (16987386447591729485026867773613239774828445346264216212159959649027857619937076822292273890878550001) (5036421631046433396772003509120036229563445625407837269614190450409503687987496401251529745100632021804488585201) := rfl
  have hBridge3 : q11EdgeS002G023082P00LogY = N3.frac (10544176249) (147983129721) := rfl
  have hInt4 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10544176249 : Int) * (10544176249 : Int) * (21899006682022313537841 : Int) = (111179652769975710001 : Int) * 147983129721 * 147983129721 := rfl
  have hBridge8 : (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) = N3.frac (111179652769975710001) (21899006682022313537841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P00LogY ^ 2) = (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) := pow_two q11EdgeS002G023082P00LogY
  have hBridge10 : (q11EdgeS002G023082P00LogY ^ 2) = N3.frac (111179652769975710001) (21899006682022313537841) := hBridge9.trans hBridge8
  have hInt11 : (5036421631046433396772003509120036229563445625407837269614190450409503687987496401251529745100632021804488585201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (110292630951767563992825647608774079598842116410769552249322675923511817257627620117946141108764674736646105261880976106231535066091041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16987386447591729485026867773613239774828445346264216212159959649027857619937076822292273890878550001 : Int) * (111179652769975710001 : Int) * (110292630951767563992825647608774079598842116410769552249322675923511817257627620117946141108764674736646105261880976106231535066091041 : Int) = (1888651726712639663269233456529423393306985342096060631981516653010599129033887903338709592665537656841745986681354260001 : Int) * 5036421631046433396772003509120036229563445625407837269614190450409503687987496401251529745100632021804488585201 * 21899006682022313537841 := rfl
  have hBridge15 : (q11EdgeS002G023082P00LogP5 * (q11EdgeS002G023082P00LogY ^ 2)) = N3.frac (1888651726712639663269233456529423393306985342096060631981516653010599129033887903338709592665537656841745986681354260001) (110292630951767563992825647608774079598842116410769552249322675923511817257627620117946141108764674736646105261880976106231535066091041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (110292630951767563992825647608774079598842116410769552249322675923511817257627620117946141108764674736646105261880976106231535066091041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (110292630951767563992825647608774079598842116410769552249322675923511817257627620117946141108764674736646105261880976106231535066091041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1888651726712639663269233456529423393306985342096060631981516653010599129033887903338709592665537656841745986681354260001 : Int) * 110292630951767563992825647608774079598842116410769552249322675923511817257627620117946141108764674736646105261880976106231535066091041 = (1888651726712639663269233456529423393306985342096060631981516653010599129033887903338709592665537656841745986681354260001 : Int) * 110292630951767563992825647608774079598842116410769552249322675923511817257627620117946141108764674736646105261880976106231535066091041 := rfl
  have hBridge19 : (q11EdgeS002G023082P00LogP5 * (q11EdgeS002G023082P00LogY ^ 2)) = q11EdgeS002G023082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P00LogY ^ 2) 5 q11EdgeS002G023082P00LogP5 q11EdgeS002G023082P00LogP6 q11EdgeS002G023082P00LogP5_exact hBridge19
def q11EdgeS002G023082P00LogPositive : QI := ⟨((420299692307 : Rat) / 274877906944), ((840599384615 : Rat) / 549755813888)⟩
theorem q11EdgeS002G023082P00LogPositive_exact : logPos q11EdgeS002G023082P00LogArgument q11EdgeS002G023082P00LogK = q11EdgeS002G023082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G023082P00LogArgument q11EdgeS002G023082P00LogK q11EdgeS002G023082P00LogDown q11EdgeS002G023082P00LogUp q11EdgeS002G023082P00LogY q11EdgeS002G023082P00LogH0 q11EdgeS002G023082P00LogP6 q11EdgeS002G023082P00LogPositive
    q11EdgeS002G023082P00LogDown_exact q11EdgeS002G023082P00LogUp_exact q11EdgeS002G023082P00LogY_exact q11EdgeS002G023082P00LogH0_exact q11EdgeS002G023082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P00LogDown = N3.frac (79263652985) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G023082P00LogUp = N3.frac (1268218447761) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G023082P00LogY = N3.frac (10544176249) (147983129721) := rfl
  have hBridge7 : q11EdgeS002G023082P00LogH0 = N3.frac (277473397835782327132340347300354104578469802546322489548041849754237442857451832984534194512464146274268071383636) (277003189707553836822460193001601992625989509397431049828780474772522702839312302068834135980534761199246872186055) := rfl
  have hBridge8 : q11EdgeS002G023082P00LogP6 = N3.frac (1888651726712639663269233456529423393306985342096060631981516653010599129033887903338709592665537656841745986681354260001) (110292630951767563992825647608774079598842116410769552249322675923511817257627620117946141108764674736646105261880976106231535066091041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (79263652985 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79263652984 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G023082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (147983129721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147983129720 rfl
  have hInt15 : (0 : Int) * 147983129721 ≤ (10544176249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10544176249 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G023082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (277003189707553836822460193001601992625989509397431049828780474772522702839312302068834135980534761199246872186055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40991798955623711488089393187314764035583891005145187590965635837494195100687487415483418616040429097497907414212483912240655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10544176249 : Int) * (277473397835782327132340347300354104578469802546322489548041849754237442857451832984534194512464146274268071383636 : Int) * (40991798955623711488089393187314764035583891005145187590965635837494195100687487415483418616040429097497907414212483912240655 : Int) = (2925728411189384016082771369788805018785963448772653316587013616636656932084038310017040238106670585609199238142371278461364 : Int) * 147983129721 * 277003189707553836822460193001601992625989509397431049828780474772522702839312302068834135980534761199246872186055 := rfl
  have hBridge21 : (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogH0) = N3.frac (2925728411189384016082771369788805018785963448772653316587013616636656932084038310017040238106670585609199238142371278461364) (40991798955623711488089393187314764035583891005145187590965635837494195100687487415483418616040429097497907414212483912240655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (40991798955623711488089393187314764035583891005145187590965635837494195100687487415483418616040429097497907414212483912240655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40991798955623711488089393187314764035583891005145187590965635837494195100687487415483418616040429097497907414212483912240655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2925728411189384016082771369788805018785963448772653316587013616636656932084038310017040238106670585609199238142371278461364 : Int) * (40991798955623711488089393187314764035583891005145187590965635837494195100687487415483418616040429097497907414212483912240655 : Int) = (5851456822378768032165542739577610037571926897545306633174027233273313864168076620034080476213341171218398476284742556922728 : Int) * 1 * 40991798955623711488089393187314764035583891005145187590965635837494195100687487415483418616040429097497907414212483912240655 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogH0)) = N3.frac (5851456822378768032165542739577610037571926897545306633174027233273313864168076620034080476213341171218398476284742556922728) (40991798955623711488089393187314764035583891005145187590965635837494195100687487415483418616040429097497907414212483912240655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (110292630951767563992825647608774079598842116410769552249322675923511817257627620117946141108764674736646105261880976106231535066091041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (16321448713405799116590486523425048079057832554213093571948604885575892727111954584626533119789693631615472107438353163590562730146310828698929561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10544176249 : Int) * (1888651726712639663269233456529423393306985342096060631981516653010599129033887903338709592665537656841745986681354260001 : Int) * (16321448713405799116590486523425048079057832554213093571948604885575892727111954584626533119789693631615472107438353163590562730146310828698929561 : Int) = (19914276679436253985538809104773720113372500409920422392203437699672333681619207146512429489292426762085850384456605919457514916249 : Int) * 147983129721 * 110292630951767563992825647608774079598842116410769552249322675923511817257627620117946141108764674736646105261880976106231535066091041 := rfl
  have hBridge31 : (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogP6) = N3.frac (19914276679436253985538809104773720113372500409920422392203437699672333681619207146512429489292426762085850384456605919457514916249) (16321448713405799116590486523425048079057832554213093571948604885575892727111954584626533119789693631615472107438353163590562730146310828698929561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (147983129721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (10544176249 : Int) * (10544176249 : Int) * (21899006682022313537841 : Int) = (111179652769975710001 : Int) * 147983129721 * 147983129721 := rfl
  have hBridge36 : (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) = N3.frac (111179652769975710001) (21899006682022313537841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G023082P00LogY ^ 2) = (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogY) := pow_two q11EdgeS002G023082P00LogY
  have hBridge38 : (q11EdgeS002G023082P00LogY ^ 2) = N3.frac (111179652769975710001) (21899006682022313537841) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 21899006682022313537841 - (111179652769975710001 : Int) * 1) * (21899006682022313537841 : Int) = (21787827029252337827840 : Int) * 1 * 21899006682022313537841 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G023082P00LogY ^ 2)) = N3.frac (21787827029252337827840) (21899006682022313537841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (16321448713405799116590486523425048079057832554213093571948604885575892727111954584626533119789693631615472107438353163590562730146310828698929561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21899006682022313537841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (16238585913873019167658326552074334678070591273418067050655456865652012120012290167517884216163233736078764441643680168512589387205268128546160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (21787827029252337827840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (19914276679436253985538809104773720113372500409920422392203437699672333681619207146512429489292426762085850384456605919457514916249 : Int) * 21899006682022313537841 * (16238585913873019167658326552074334678070591273418067050655456865652012120012290167517884216163233736078764441643680168512589387205268128546160640 : Int) = (19914276679436253985538809104773720113372500409920422392203437699672333681619207146512429489292426762085850384456605919457514916249 : Int) * 16321448713405799116590486523425048079057832554213093571948604885575892727111954584626533119789693631615472107438353163590562730146310828698929561 * (21787827029252337827840 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogP6) / ((1 : Rat) - (q11EdgeS002G023082P00LogY ^ 2))) = N3.frac (19914276679436253985538809104773720113372500409920422392203437699672333681619207146512429489292426762085850384456605919457514916249) (16238585913873019167658326552074334678070591273418067050655456865652012120012290167517884216163233736078764441643680168512589387205268128546160640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16238585913873019167658326552074334678070591273418067050655456865652012120012290167517884216163233736078764441643680168512589387205268128546160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (19914276679436253985538809104773720113372500409920422392203437699672333681619207146512429489292426762085850384456605919457514916249 : Int) * (8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320 : Int) = (19914276679436253985538809104773720113372500409920422392203437699672333681619207146512429489292426762085850384456605919457514916249 : Int) * 1 * 16238585913873019167658326552074334678070591273418067050655456865652012120012290167517884216163233736078764441643680168512589387205268128546160640 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogP6) / ((1 : Rat) - (q11EdgeS002G023082P00LogY ^ 2)))) = N3.frac (19914276679436253985538809104773720113372500409920422392203437699672333681619207146512429489292426762085850384456605919457514916249) (8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G023082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G023082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G023082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G023082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1268218447761 : Int) * 68719476736 - (79263652985 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS002G023082P00LogUp - q11EdgeS002G023082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1268218447760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (79263652985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1268218447760 : Int) = (1 : Int) * 1099511627776 * (79263652985 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G023082P00LogUp - q11EdgeS002G023082P00LogDown) / q11EdgeS002G023082P00LogDown) = N3.frac (1) (1268218447760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (40991798955623711488089393187314764035583891005145187590965635837494195100687487415483418616040429097497907414212483912240655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2706430985645503194609721092012389113011765212236344508442576144275335353335381694586314036027205622679794073607280028085431564534211354757693440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((5851456822378768032165542739577610037571926897545306633174027233273313864168076620034080476213341171218398476284742556922728 : Int) * 8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320 - (19914276679436253985538809104773720113372500409920422392203437699672333681619207146512429489292426762085850384456605919457514916249 : Int) * 40991798955623711488089393187314764035583891005145187590965635837494195100687487415483418616040429097497907414212483912240655) * (2706430985645503194609721092012389113011765212236344508442576144275335353335381694586314036027205622679794073607280028085431564534211354757693440 : Int) = (386334936712499780426549765281385560778877291505202289273960061427979185735526919447694705002988481416867710049452703443135004988822607307898061 : Int) * 40991798955623711488089393187314764035583891005145187590965635837494195100687487415483418616040429097497907414212483912240655 * 8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogP6) / ((1 : Rat) - (q11EdgeS002G023082P00LogY ^ 2))))) = N3.frac (386334936712499780426549765281385560778877291505202289273960061427979185735526919447694705002988481416867710049452703443135004988822607307898061) (2706430985645503194609721092012389113011765212236344508442576144275335353335381694586314036027205622679794073607280028085431564534211354757693440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G023082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2706430985645503194609721092012389113011765212236344508442576144275335353335381694586314036027205622679794073607280028085431564534211354757693440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (258105372013616866551372632218588744450737496589312029690034498622449431737459344347602275469513475673655898438194277580779224828168044544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((386334936712499780426549765281385560778877291505202289273960061427979185735526919447694705002988481416867710049452703443135004988822607307898061 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2706430985645503194609721092012389113011765212236344508442576144275335353335381694586314036027205622679794073607280028085431564534211354757693440) * (258105372013616866551372632218588744450737496589312029690034498622449431737459344347602275469513475673655898438194277580779224828168044544000000000000000000000 : Int) = (394653792464543198568539014804077732574309035972423531856436629746741963285316918032606414626522374737903766240624308761439605561132306144964447452997323669821 : Int) * 2706430985645503194609721092012389113011765212236344508442576144275335353335381694586314036027205622679794073607280028085431564534211354757693440 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogP6) / ((1 : Rat) - (q11EdgeS002G023082P00LogY ^ 2))))) + ((q11EdgeS002G023082P00LogK : Rat) * L2.lo)) = N3.frac (394653792464543198568539014804077732574309035972423531856436629746741963285316918032606414626522374737903766240624308761439605561132306144964447452997323669821) (258105372013616866551372632218588744450737496589312029690034498622449431737459344347602275469513475673655898438194277580779224828168044544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (40991798955623711488089393187314764035583891005145187590965635837494195100687487415483418616040429097497907414212483912240655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((5851456822378768032165542739577610037571926897545306633174027233273313864168076620034080476213341171218398476284742556922728 : Int) * 8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320 + (19914276679436253985538809104773720113372500409920422392203437699672333681619207146512429489292426762085850384456605919457514916249 : Int) * 40991798955623711488089393187314764035583891005145187590965635837494195100687487415483418616040429097497907414212483912240655) * (8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320 : Int) = (1159004810137539169833008168352127759954841421955833612822700025128721964081980103010447353423258469109581715001882282030173928178306736953526681 : Int) * 40991798955623711488089393187314764035583891005145187590965635837494195100687487415483418616040429097497907414212483912240655 * 8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogP6) / ((1 : Rat) - (q11EdgeS002G023082P00LogY ^ 2))))) = N3.frac (1159004810137539169833008168352127759954841421955833612822700025128721964081980103010447353423258469109581715001882282030173928178306736953526681) (8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1268218447760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1159004810137539169833008168352127759954841421955833612822700025128721964081980103010447353423258469109581715001882282030173928178306736953526681 : Int) * 1268218447760 + (1 : Int) * 8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320) * (8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320 : Int) = (1159004810143941294775503106392981703128077862450044150718391921435448597935866762593985396534746208999987941328702656858264057050961273219221913 : Int) * 8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320 * 1268218447760 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogP6) / ((1 : Rat) - (q11EdgeS002G023082P00LogY ^ 2))))) + ((q11EdgeS002G023082P00LogUp - q11EdgeS002G023082P00LogDown) / q11EdgeS002G023082P00LogDown)) = N3.frac (1159004810143941294775503106392981703128077862450044150718391921435448597935866762593985396534746208999987941328702656858264057050961273219221913) (8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G023082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (774316116040850599654117896655766233352212489767936089070103495867348295212378033042806826408540427020967695314582832742337674484504133632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1159004810143941294775503106392981703128077862450044150718391921435448597935866762593985396534746208999987941328702656858264057050961273219221913 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320) * (774316116040850599654117896655766233352212489767936089070103495867348295212378033042806826408540427020967695314582832742337674484504133632000000000000000000000 : Int) = (1183961377394243948266813600166198388606478163299666494156973761808826459369266094246416321596946985560614403064954188898086231398795433322134736343520061307977 : Int) * 8119292956936509583829163276037167339035295636709033525327728432826006060006145083758942108081616868039382220821840084256294693602634064273080320 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogP6) / ((1 : Rat) - (q11EdgeS002G023082P00LogY ^ 2))))) + ((q11EdgeS002G023082P00LogUp - q11EdgeS002G023082P00LogDown) / q11EdgeS002G023082P00LogDown)) + ((q11EdgeS002G023082P00LogK : Rat) * L2.hi)) = N3.frac (1183961377394243948266813600166198388606478163299666494156973761808826459369266094246416321596946985560614403064954188898086231398795433322134736343520061307977) (774316116040850599654117896655766233352212489767936089070103495867348295212378033042806826408540427020967695314582832742337674484504133632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (258105372013616866551372632218588744450737496589312029690034498622449431737459344347602275469513475673655898438194277580779224828168044544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1681198769228 : Int) * 258105372013616866551372632218588744450737496589312029690034498622449431737459344347602275469513475673655898438194277580779224828168044544000000000000000000000 ≤ (394653792464543198568539014804077732574309035972423531856436629746741963285316918032606414626522374737903766240624308761439605561132306144964447452997323669821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233822919454335149500773231540052877643504465017036494909632596800181925185862257748520211646816747795042929206653041327947533818346552661504598376421676548096 rfl
  have hInt114 : (394653792464543198568539014804077732574309035972423531856436629746741963285316918032606414626522374737903766240624308761439605561132306144964447452997323669821 : Int) * 1099511627776 < ((1681198769228 : Int)+1) * 258105372013616866551372632218588744450737496589312029690034498622449431737459344347602275469513475673655898438194277580779224828168044544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24282452559281717050599400678535866807233031572275534780401901822267506551597086599082063822696727878612969231541236252831691009821491882495401623578323451903 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogP6) / ((1 : Rat) - (q11EdgeS002G023082P00LogY ^ 2))))) + ((q11EdgeS002G023082P00LogK : Rat) * L2.lo))) = N3.frac (1681198769228) 1099511627776 := root129_rdn_cert (1681198769228 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (774316116040850599654117896655766233352212489767936089070103495867348295212378033042806826408540427020967695314582832742337674484504133632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1681198769230 : Int)-1) * 774316116040850599654117896655766233352212489767936089070103495867348295212378033042806826408540427020967695314582832742337674484504133632000000000000000000000 < (1183961377394243948266813600166198388606478163299666494156973761808826459369266094246416321596946985560614403064954188898086231398795433322134736343520061307977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602640426911734520175207792780168966279141496271697356708640706479187233520307383995863643786525889173015312214118832836581803174289718528328918445106923569151 rfl
  have hInt118 : (1183961377394243948266813600166198388606478163299666494156973761808826459369266094246416321596946985560614403064954188898086231398795433322134736343520061307977 : Int) * 1099511627776 ≤ (1681198769230 : Int) * 774316116040850599654117896655766233352212489767936089070103495867348295212378033042806826408540427020967695314582832742337674484504133632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171675689129116079478910103875597267073070993496238732361462789388161061692070649046943182622014537847952383100463999905755871310214415103671081554893076430848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogP6) / ((1 : Rat) - (q11EdgeS002G023082P00LogY ^ 2))))) + ((q11EdgeS002G023082P00LogUp - q11EdgeS002G023082P00LogDown) / q11EdgeS002G023082P00LogDown)) + ((q11EdgeS002G023082P00LogK : Rat) * L2.hi))) = N3.frac (1681198769230) 1099511627776 := root129_rup_cert (1681198769230 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G023082P00LogPositive.lo = N3.frac (420299692307) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G023082P00LogPositive.hi = N3.frac (840599384615) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1681198769228 : Int) * 274877906944 = (420299692307 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogP6) / ((1 : Rat) - (q11EdgeS002G023082P00LogY ^ 2))))) + ((q11EdgeS002G023082P00LogK : Rat) * L2.lo))) = q11EdgeS002G023082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1681198769230 : Int) * 549755813888 = (840599384615 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P00LogY * q11EdgeS002G023082P00LogP6) / ((1 : Rat) - (q11EdgeS002G023082P00LogY ^ 2))))) + ((q11EdgeS002G023082P00LogUp - q11EdgeS002G023082P00LogDown) / q11EdgeS002G023082P00LogDown)) + ((q11EdgeS002G023082P00LogK : Rat) * L2.hi))) = q11EdgeS002G023082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G023082P00LogValue : QI := ⟨((420299692307 : Rat) / 274877906944), ((840599384615 : Rat) / 549755813888)⟩
theorem q11EdgeS002G023082P00LogValue_exact : logI q11EdgeS002G023082P00LogArgument = q11EdgeS002G023082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G023082P00LogArgument q11EdgeS002G023082P00LogK q11EdgeS002G023082P00LogPositive q11EdgeS002G023082P00LogValue q11EdgeS002G023082P00LogK_exact q11EdgeS002G023082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P00LogArgument = N3.frac (116808277841263745985485531804005860867327681) (25317416714321952595474113293215092025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25317416714321952595474113293215092025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25317416714321952595474113293215092024999999 rfl
  have hInt7 : (0 : Int) * 25317416714321952595474113293215092025000000 < (116808277841263745985485531804005860867327681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116808277841263745985485531804005860867327680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G023082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082P00LogPositive.lo = N3.frac (420299692307) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G023082P00LogPositive.hi = N3.frac (840599384615) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G023082P00LogValue.lo = N3.frac (420299692307) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G023082P00LogValue.hi = N3.frac (840599384615) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (420299692307 : Int) * 274877906944 = (420299692307 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G023082P00LogPositive.lo = q11EdgeS002G023082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (840599384615 : Int) * 549755813888 = (840599384615 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G023082P00LogPositive.hi = q11EdgeS002G023082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G023082P00AtanMagnitude : Rat := ((3589779016876916185653 : Rat) / 303618424850000000000)
def q11EdgeS002G023082P00AtanReduced : Rat := ((303618424850000000000 : Rat) / 3589779016876916185653)
def q11EdgeS002G023082P00AtanRatio : Rat := ((303618424850000000000 : Rat) / 3589779016876916185653)
def q11EdgeS002G023082P00AtanDown : Rat := ((92995136179 : Rat) / 1099511627776)
def q11EdgeS002G023082P00AtanUp : Rat := ((23248784045 : Rat) / 274877906944)
def q11EdgeS002G023082P00AtanIndex : Nat := 0
theorem q11EdgeS002G023082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G023082P00AtanArgument = q11EdgeS002G023082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G023082P00AtanArgument = N3.frac (3589779016876916185653) (303618424850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (303618424850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303618424849999999999 rfl
  have hInt5 : (0 : Int) * 303618424850000000000 ≤ (3589779016876916185653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3589779016876916185653 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G023082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G023082P00AtanMagnitude = N3.frac (3589779016876916185653) (303618424850000000000) := rfl
  have hInt8 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3589779016876916185653 : Int) * 303618424850000000000 = (3589779016876916185653 : Int) * 303618424850000000000 := rfl
  have hBridge11 : q11EdgeS002G023082P00AtanArgument = q11EdgeS002G023082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G023082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G023082P00AtanMagnitude = q11EdgeS002G023082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G023082P00AtanMagnitude = N3.frac (3589779016876916185653) (303618424850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (303618424850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303618424849999999999 rfl
  have hInt5 : (1 : Int) * 303618424850000000000 < (3589779016876916185653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3286160592026916185652 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G023082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3589779016876916185653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3589779016876916185653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 303618424850000000000 * (3589779016876916185653 : Int) = (303618424850000000000 : Int) * 1 * (3589779016876916185653 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G023082P00AtanMagnitude) = N3.frac (303618424850000000000) (3589779016876916185653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G023082P00AtanReduced = N3.frac (303618424850000000000) (3589779016876916185653) := rfl
  have hInt14 : (3589779016876916185653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3589779016876916185653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (303618424850000000000 : Int) * 3589779016876916185653 = (303618424850000000000 : Int) * 3589779016876916185653 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G023082P00AtanMagnitude) = q11EdgeS002G023082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G023082P00AtanIndex_exact : atIdx q11EdgeS002G023082P00AtanReduced = q11EdgeS002G023082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G023082P00AtanReduced = N3.frac (303618424850000000000) (3589779016876916185653) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3589779016876916185653 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3589779016876916185652 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (303618424850000000000 : Int) * 8 < (1 : Int) * 3589779016876916185653 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160831618076916185652 rfl
  have hBridge13 : q11EdgeS002G023082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G023082P00AtanIndex]
theorem q11EdgeS002G023082P00AtanRatio_exact : (q11EdgeS002G023082P00AtanReduced - (q11EdgeS002G023082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G023082P00AtanReduced * ((q11EdgeS002G023082P00AtanIndex : Rat) / 4)) = q11EdgeS002G023082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G023082P00AtanReduced = N3.frac (303618424850000000000) (3589779016876916185653) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G023082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G023082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G023082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G023082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3589779016876916185653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3589779016876916185653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((303618424850000000000 : Int) * 1 - (0 : Int) * 3589779016876916185653) * (3589779016876916185653 : Int) = (303618424850000000000 : Int) * 3589779016876916185653 * 1 := rfl
  have hBridge16 : (q11EdgeS002G023082P00AtanReduced - ((q11EdgeS002G023082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (303618424850000000000) (3589779016876916185653) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3589779016876916185653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (303618424850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3589779016876916185653 * 1 := rfl
  have hBridge22 : (q11EdgeS002G023082P00AtanReduced * ((q11EdgeS002G023082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G023082P00AtanReduced * ((q11EdgeS002G023082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3589779016876916185653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3589779016876916185653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (303618424850000000000 : Int) * 1 * (3589779016876916185653 : Int) = (303618424850000000000 : Int) * 3589779016876916185653 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082P00AtanReduced - ((q11EdgeS002G023082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082P00AtanReduced * ((q11EdgeS002G023082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (303618424850000000000) (3589779016876916185653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G023082P00AtanRatio = N3.frac (303618424850000000000) (3589779016876916185653) := rfl
  have hInt35 : (3589779016876916185653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3589779016876916185653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (303618424850000000000 : Int) * 3589779016876916185653 = (303618424850000000000 : Int) * 3589779016876916185653 := rfl
  have hBridge38 : ((q11EdgeS002G023082P00AtanReduced - ((q11EdgeS002G023082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082P00AtanReduced * ((q11EdgeS002G023082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G023082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G023082P00AtanDown_exact : rdn q11EdgeS002G023082P00AtanRatio = q11EdgeS002G023082P00AtanDown := by
  have hBridge1 : q11EdgeS002G023082P00AtanRatio = N3.frac (303618424850000000000) (3589779016876916185653) := rfl
  have hInt2 : 0 < (3589779016876916185653 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (92995136179 : Int) * 3589779016876916185653 ≤ (303618424850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2623068667230018960113 rfl
  have hInt4 : (303618424850000000000 : Int) * 1099511627776 < ((92995136179 : Int)+1) * 3589779016876916185653 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 966710349646897225539 rfl
  have hBridge5 : (rdn q11EdgeS002G023082P00AtanRatio) = N3.frac (92995136179) 1099511627776 := root129_rdn_cert (92995136179 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082P00AtanDown = N3.frac (92995136179) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92995136179 : Int) * 1099511627776 = (92995136179 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G023082P00AtanRatio) = q11EdgeS002G023082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G023082P00AtanUp_exact : rup q11EdgeS002G023082P00AtanRatio = q11EdgeS002G023082P00AtanUp := by
  have hBridge1 : q11EdgeS002G023082P00AtanRatio = N3.frac (303618424850000000000) (3589779016876916185653) := rfl
  have hInt2 : 0 < (3589779016876916185653 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((92995136180 : Int)-1) * 3589779016876916185653 < (303618424850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2623068667230018960112 rfl
  have hInt4 : (303618424850000000000 : Int) * 1099511627776 ≤ (92995136180 : Int) * 3589779016876916185653 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 966710349646897225540 rfl
  have hBridge5 : (rup q11EdgeS002G023082P00AtanRatio) = N3.frac (92995136180) 1099511627776 := root129_rup_cert (92995136180 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082P00AtanUp = N3.frac (23248784045) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92995136180 : Int) * 274877906944 = (23248784045 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G023082P00AtanRatio) = q11EdgeS002G023082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G023082P00AtanH0 : Rat := ((811477411168577048558652599255765424699479145147425963467414937756739720871004635490430464841403812118000095574490305572263 : Rat) / (315 * 2 ^ 400))
def q11EdgeS002G023082P00AtanH1 : Rat := ((223320898993116673508254218827434394048323746462749981257287533096458585229088696784733170929829297 : Rat) / (315 * 2 ^ 320))
def q11EdgeS002G023082P00AtanH2 : Rat := ((110745746836857159307307870045215934558302624370299426657674080368676564663 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G023082P00AtanH3 : Rat := ((13080758735807946510045319751405667293954022958445 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G023082P00AtanH4 : Rat := ((1201850105234942193571597 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G023082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082P00AtanP1 : Rat := ((8648095352950754720041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G023082P00AtanP2 : Rat := ((74789553233728438855461201236544240287041681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G023082P00AtanP3 : Rat := ((646787187769870002442855162352738897814324489478784058899253028921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G023082P00AtanP4 : Rat := ((5593477272900699985404532828459447392641052450162274309172255943611474643327806631305761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G023082P00AtanP5 : Rat := ((48372924810608204019975809364147779712241960481748587324759227809137682834941788197542428517260564105825456201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G023082P00AtanP6 : Rat := ((418333666263257076064094658074474400574162304464441983554094256167411438836318301127093664933199705845634486257831492859592862424241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G023082P00AtanH6_exact : hsum (-q11EdgeS002G023082P00AtanDown ^ 2) 6 0 = q11EdgeS002G023082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G023082P00AtanDown = N3.frac (92995136179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92995136179 : Int) * (92995136179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648095352950754720041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P00AtanDown ^ 2) = (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) := pow_two q11EdgeS002G023082P00AtanDown
  have hBridge8 : (q11EdgeS002G023082P00AtanDown ^ 2) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P00AtanDown ^ 2)) = N3.frac (-8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G023082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G023082P00AtanH5_exact : hsum (-q11EdgeS002G023082P00AtanDown ^ 2) 5 1 = q11EdgeS002G023082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G023082P00AtanDown = N3.frac (92995136179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92995136179 : Int) * (92995136179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648095352950754720041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P00AtanDown ^ 2) = (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) := pow_two q11EdgeS002G023082P00AtanDown
  have hBridge8 : (q11EdgeS002G023082P00AtanDown ^ 2) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P00AtanDown ^ 2)) = N3.frac (-8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8648095352950754720041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P00AtanDown ^ 2)) * q11EdgeS002G023082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082P00AtanDown ^ 2)) * q11EdgeS002G023082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082P00AtanDown ^ 2)) * q11EdgeS002G023082P00AtanH6)) = q11EdgeS002G023082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P00AtanDown ^ 2) 5 0 q11EdgeS002G023082P00AtanH6 q11EdgeS002G023082P00AtanH5 q11EdgeS002G023082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c93565f150241773 : q11EdgeS002G023082P00AtanH4 = N3.frac (1201850105234942193571597) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G023082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P00AtanH4_exact : hsum (-q11EdgeS002G023082P00AtanDown ^ 2) 4 2 = q11EdgeS002G023082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G023082P00AtanDown = N3.frac (92995136179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92995136179 : Int) * (92995136179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648095352950754720041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P00AtanDown ^ 2) = (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) := pow_two q11EdgeS002G023082P00AtanDown
  have hBridge8 : (q11EdgeS002G023082P00AtanDown ^ 2) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P00AtanDown ^ 2)) = N3.frac (-8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P00AtanH4 = N3.frac (1201850105234942193571597) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c93565f150241773
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-8648095352950754720041 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-786190486631886792731 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P00AtanDown ^ 2)) * q11EdgeS002G023082P00AtanH5) = N3.frac (-786190486631886792731) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-786190486631886792731 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1201850105234942193571597 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082P00AtanDown ^ 2)) * q11EdgeS002G023082P00AtanH5)) = N3.frac (1201850105234942193571597) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1201850105234942193571597 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1201850105234942193571597 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082P00AtanDown ^ 2)) * q11EdgeS002G023082P00AtanH5)) = q11EdgeS002G023082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P00AtanDown ^ 2) 4 1 q11EdgeS002G023082P00AtanH5 q11EdgeS002G023082P00AtanH4 q11EdgeS002G023082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bdd9ed115034fa82 : q11EdgeS002G023082P00AtanH3 = N3.frac (13080758735807946510045319751405667293954022958445) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G023082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P00AtanH3_exact : hsum (-q11EdgeS002G023082P00AtanDown ^ 2) 3 3 = q11EdgeS002G023082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G023082P00AtanDown = N3.frac (92995136179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92995136179 : Int) * (92995136179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648095352950754720041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P00AtanDown ^ 2) = (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) := pow_two q11EdgeS002G023082P00AtanDown
  have hBridge8 : (q11EdgeS002G023082P00AtanDown ^ 2) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P00AtanDown ^ 2)) = N3.frac (-8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P00AtanH3 = N3.frac (13080758735807946510045319751405667293954022958445) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bdd9ed115034fa82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P00AtanH4 = N3.frac (1201850105234942193571597) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c93565f150241773
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-8648095352950754720041 : Int) * (1201850105234942193571597 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-10393714310025679112549106148697126135624275477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P00AtanDown ^ 2)) * q11EdgeS002G023082P00AtanH4) = N3.frac (-10393714310025679112549106148697126135624275477) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-10393714310025679112549106148697126135624275477 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13080758735807946510045319751405667293954022958445 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082P00AtanDown ^ 2)) * q11EdgeS002G023082P00AtanH4)) = N3.frac (13080758735807946510045319751405667293954022958445) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13080758735807946510045319751405667293954022958445 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13080758735807946510045319751405667293954022958445 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082P00AtanDown ^ 2)) * q11EdgeS002G023082P00AtanH4)) = q11EdgeS002G023082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P00AtanDown ^ 2) 3 2 q11EdgeS002G023082P00AtanH4 q11EdgeS002G023082P00AtanH3 q11EdgeS002G023082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f2bd27280cfa2317 : q11EdgeS002G023082P00AtanH2 = N3.frac (110745746836857159307307870045215934558302624370299426657674080368676564663) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G023082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P00AtanH2_exact : hsum (-q11EdgeS002G023082P00AtanDown ^ 2) 2 4 = q11EdgeS002G023082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G023082P00AtanDown = N3.frac (92995136179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92995136179 : Int) * (92995136179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648095352950754720041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P00AtanDown ^ 2) = (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) := pow_two q11EdgeS002G023082P00AtanDown
  have hBridge8 : (q11EdgeS002G023082P00AtanDown ^ 2) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P00AtanDown ^ 2)) = N3.frac (-8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P00AtanH2 = N3.frac (110745746836857159307307870045215934558302624370299426657674080368676564663) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2bd27280cfa2317
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P00AtanH3 = N3.frac (13080758735807946510045319751405667293954022958445) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bdd9ed115034fa82
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-8648095352950754720041 : Int) * (13080758735807946510045319751405667293954022958445 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-113123648836210691287974500317586387765772226572913540797422062551696245 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P00AtanDown ^ 2)) * q11EdgeS002G023082P00AtanH3) = N3.frac (-113123648836210691287974500317586387765772226572913540797422062551696245) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-113123648836210691287974500317586387765772226572913540797422062551696245 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110745746836857159307307870045215934558302624370299426657674080368676564663 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082P00AtanDown ^ 2)) * q11EdgeS002G023082P00AtanH3)) = N3.frac (110745746836857159307307870045215934558302624370299426657674080368676564663) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110745746836857159307307870045215934558302624370299426657674080368676564663 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110745746836857159307307870045215934558302624370299426657674080368676564663 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082P00AtanDown ^ 2)) * q11EdgeS002G023082P00AtanH3)) = q11EdgeS002G023082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P00AtanDown ^ 2) 2 3 q11EdgeS002G023082P00AtanH3 q11EdgeS002G023082P00AtanH2 q11EdgeS002G023082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_36dd3385b231f684 : q11EdgeS002G023082P00AtanH1 = N3.frac (223320898993116673508254218827434394048323746462749981257287533096458585229088696784733170929829297) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G023082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P00AtanH1_exact : hsum (-q11EdgeS002G023082P00AtanDown ^ 2) 1 5 = q11EdgeS002G023082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G023082P00AtanDown = N3.frac (92995136179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92995136179 : Int) * (92995136179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648095352950754720041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P00AtanDown ^ 2) = (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) := pow_two q11EdgeS002G023082P00AtanDown
  have hBridge8 : (q11EdgeS002G023082P00AtanDown ^ 2) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P00AtanDown ^ 2)) = N3.frac (-8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P00AtanH1 = N3.frac (223320898993116673508254218827434394048323746462749981257287533096458585229088696784733170929829297) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36dd3385b231f684
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P00AtanH2 = N3.frac (110745746836857159307307870045215934558302624370299426657674080368676564663) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2bd27280cfa2317
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-8648095352950754720041 : Int) * (110745746836857159307307870045215934558302624370299426657674080368676564663 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-957739778578885143223060320368577984960228384698559587151835724874485977878560967677848198511183 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P00AtanDown ^ 2)) * q11EdgeS002G023082P00AtanH2) = N3.frac (-957739778578885143223060320368577984960228384698559587151835724874485977878560967677848198511183) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-957739778578885143223060320368577984960228384698559587151835724874485977878560967677848198511183 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223320898993116673508254218827434394048323746462749981257287533096458585229088696784733170929829297 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082P00AtanDown ^ 2)) * q11EdgeS002G023082P00AtanH2)) = N3.frac (223320898993116673508254218827434394048323746462749981257287533096458585229088696784733170929829297) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223320898993116673508254218827434394048323746462749981257287533096458585229088696784733170929829297 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223320898993116673508254218827434394048323746462749981257287533096458585229088696784733170929829297 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082P00AtanDown ^ 2)) * q11EdgeS002G023082P00AtanH2)) = q11EdgeS002G023082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P00AtanDown ^ 2) 1 4 q11EdgeS002G023082P00AtanH2 q11EdgeS002G023082P00AtanH1 q11EdgeS002G023082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c9dd02832f125ea5 : q11EdgeS002G023082P00AtanH0 = N3.frac (811477411168577048558652599255765424699479145147425963467414937756739720871004635490430464841403812118000095574490305572263) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G023082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P00AtanH0_exact : hsum (-q11EdgeS002G023082P00AtanDown ^ 2) 0 6 = q11EdgeS002G023082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G023082P00AtanDown = N3.frac (92995136179) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92995136179 : Int) * (92995136179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648095352950754720041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P00AtanDown ^ 2) = (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) := pow_two q11EdgeS002G023082P00AtanDown
  have hBridge8 : (q11EdgeS002G023082P00AtanDown ^ 2) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P00AtanDown ^ 2)) = N3.frac (-8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P00AtanH0 = N3.frac (811477411168577048558652599255765424699479145147425963467414937756739720871004635490430464841403812118000095574490305572263) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9dd02832f125ea5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P00AtanH1 = N3.frac (223320898993116673508254218827434394048323746462749981257287533096458585229088696784733170929829297) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36dd3385b231f684
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-8648095352950754720041 : Int) * (223320898993116673508254218827434394048323746462749981257287533096458585229088696784733170929829297 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-1931300428799157182961939925183315714378179593779443074242759553564280064300340817907821441839604784309403596925154841177 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P00AtanDown ^ 2)) * q11EdgeS002G023082P00AtanH1) = N3.frac (-1931300428799157182961939925183315714378179593779443074242759553564280064300340817907821441839604784309403596925154841177) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-1931300428799157182961939925183315714378179593779443074242759553564280064300340817907821441839604784309403596925154841177 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (811477411168577048558652599255765424699479145147425963467414937756739720871004635490430464841403812118000095574490305572263 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082P00AtanDown ^ 2)) * q11EdgeS002G023082P00AtanH1)) = N3.frac (811477411168577048558652599255765424699479145147425963467414937756739720871004635490430464841403812118000095574490305572263) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (811477411168577048558652599255765424699479145147425963467414937756739720871004635490430464841403812118000095574490305572263 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (811477411168577048558652599255765424699479145147425963467414937756739720871004635490430464841403812118000095574490305572263 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082P00AtanDown ^ 2)) * q11EdgeS002G023082P00AtanH1)) = q11EdgeS002G023082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P00AtanDown ^ 2) 0 5 q11EdgeS002G023082P00AtanH1 q11EdgeS002G023082P00AtanH0 q11EdgeS002G023082P00AtanH1_exact hBridge33
theorem q11EdgeS002G023082P00AtanP0_exact : (q11EdgeS002G023082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G023082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G023082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c6f2360827fe4366 : q11EdgeS002G023082P00AtanP1 = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G023082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P00AtanP1_exact : (q11EdgeS002G023082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G023082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G023082P00AtanP1 = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6f2360827fe4366
  have hBridge2 : q11EdgeS002G023082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082P00AtanDown = N3.frac (92995136179) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92995136179 : Int) * (92995136179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648095352950754720041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P00AtanDown ^ 2) = (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) := pow_two q11EdgeS002G023082P00AtanDown
  have hBridge10 : (q11EdgeS002G023082P00AtanDown ^ 2) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8648095352950754720041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648095352950754720041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P00AtanP0 * (q11EdgeS002G023082P00AtanDown ^ 2)) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8648095352950754720041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8648095352950754720041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P00AtanP0 * (q11EdgeS002G023082P00AtanDown ^ 2)) = q11EdgeS002G023082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P00AtanDown ^ 2) 0 q11EdgeS002G023082P00AtanP0 q11EdgeS002G023082P00AtanP1 q11EdgeS002G023082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0d7d641c8ad29d3c : q11EdgeS002G023082P00AtanP2 = N3.frac (74789553233728438855461201236544240287041681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G023082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P00AtanP2_exact : (q11EdgeS002G023082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G023082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G023082P00AtanP2 = N3.frac (74789553233728438855461201236544240287041681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0d7d641c8ad29d3c
  have hBridge2 : q11EdgeS002G023082P00AtanP1 = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6f2360827fe4366
  have hBridge3 : q11EdgeS002G023082P00AtanDown = N3.frac (92995136179) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92995136179 : Int) * (92995136179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648095352950754720041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P00AtanDown ^ 2) = (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) := pow_two q11EdgeS002G023082P00AtanDown
  have hBridge10 : (q11EdgeS002G023082P00AtanDown ^ 2) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8648095352950754720041 : Int) * (8648095352950754720041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (74789553233728438855461201236544240287041681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P00AtanP1 * (q11EdgeS002G023082P00AtanDown ^ 2)) = N3.frac (74789553233728438855461201236544240287041681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74789553233728438855461201236544240287041681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (74789553233728438855461201236544240287041681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P00AtanP1 * (q11EdgeS002G023082P00AtanDown ^ 2)) = q11EdgeS002G023082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P00AtanDown ^ 2) 1 q11EdgeS002G023082P00AtanP1 q11EdgeS002G023082P00AtanP2 q11EdgeS002G023082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7a4d70436c86fbe8 : q11EdgeS002G023082P00AtanP3 = N3.frac (646787187769870002442855162352738897814324489478784058899253028921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G023082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P00AtanP3_exact : (q11EdgeS002G023082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G023082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G023082P00AtanP3 = N3.frac (646787187769870002442855162352738897814324489478784058899253028921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a4d70436c86fbe8
  have hBridge2 : q11EdgeS002G023082P00AtanP2 = N3.frac (74789553233728438855461201236544240287041681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0d7d641c8ad29d3c
  have hBridge3 : q11EdgeS002G023082P00AtanDown = N3.frac (92995136179) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92995136179 : Int) * (92995136179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648095352950754720041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P00AtanDown ^ 2) = (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) := pow_two q11EdgeS002G023082P00AtanDown
  have hBridge10 : (q11EdgeS002G023082P00AtanDown ^ 2) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74789553233728438855461201236544240287041681 : Int) * (8648095352950754720041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (646787187769870002442855162352738897814324489478784058899253028921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P00AtanP2 * (q11EdgeS002G023082P00AtanDown ^ 2)) = N3.frac (646787187769870002442855162352738897814324489478784058899253028921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (646787187769870002442855162352738897814324489478784058899253028921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (646787187769870002442855162352738897814324489478784058899253028921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P00AtanP2 * (q11EdgeS002G023082P00AtanDown ^ 2)) = q11EdgeS002G023082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P00AtanDown ^ 2) 2 q11EdgeS002G023082P00AtanP2 q11EdgeS002G023082P00AtanP3 q11EdgeS002G023082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9142d06ed9f58501 : q11EdgeS002G023082P00AtanP4 = N3.frac (5593477272900699985404532828459447392641052450162274309172255943611474643327806631305761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G023082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P00AtanP4_exact : (q11EdgeS002G023082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G023082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G023082P00AtanP4 = N3.frac (5593477272900699985404532828459447392641052450162274309172255943611474643327806631305761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9142d06ed9f58501
  have hBridge2 : q11EdgeS002G023082P00AtanP3 = N3.frac (646787187769870002442855162352738897814324489478784058899253028921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a4d70436c86fbe8
  have hBridge3 : q11EdgeS002G023082P00AtanDown = N3.frac (92995136179) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92995136179 : Int) * (92995136179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648095352950754720041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P00AtanDown ^ 2) = (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) := pow_two q11EdgeS002G023082P00AtanDown
  have hBridge10 : (q11EdgeS002G023082P00AtanDown ^ 2) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (646787187769870002442855162352738897814324489478784058899253028921 : Int) * (8648095352950754720041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5593477272900699985404532828459447392641052450162274309172255943611474643327806631305761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P00AtanP3 * (q11EdgeS002G023082P00AtanDown ^ 2)) = N3.frac (5593477272900699985404532828459447392641052450162274309172255943611474643327806631305761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5593477272900699985404532828459447392641052450162274309172255943611474643327806631305761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5593477272900699985404532828459447392641052450162274309172255943611474643327806631305761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P00AtanP3 * (q11EdgeS002G023082P00AtanDown ^ 2)) = q11EdgeS002G023082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P00AtanDown ^ 2) 3 q11EdgeS002G023082P00AtanP3 q11EdgeS002G023082P00AtanP4 q11EdgeS002G023082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cea20463c18c3d55 : q11EdgeS002G023082P00AtanP5 = N3.frac (48372924810608204019975809364147779712241960481748587324759227809137682834941788197542428517260564105825456201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G023082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P00AtanP5_exact : (q11EdgeS002G023082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G023082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G023082P00AtanP5 = N3.frac (48372924810608204019975809364147779712241960481748587324759227809137682834941788197542428517260564105825456201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cea20463c18c3d55
  have hBridge2 : q11EdgeS002G023082P00AtanP4 = N3.frac (5593477272900699985404532828459447392641052450162274309172255943611474643327806631305761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9142d06ed9f58501
  have hBridge3 : q11EdgeS002G023082P00AtanDown = N3.frac (92995136179) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92995136179 : Int) * (92995136179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648095352950754720041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P00AtanDown ^ 2) = (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) := pow_two q11EdgeS002G023082P00AtanDown
  have hBridge10 : (q11EdgeS002G023082P00AtanDown ^ 2) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5593477272900699985404532828459447392641052450162274309172255943611474643327806631305761 : Int) * (8648095352950754720041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (48372924810608204019975809364147779712241960481748587324759227809137682834941788197542428517260564105825456201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P00AtanP4 * (q11EdgeS002G023082P00AtanDown ^ 2)) = N3.frac (48372924810608204019975809364147779712241960481748587324759227809137682834941788197542428517260564105825456201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48372924810608204019975809364147779712241960481748587324759227809137682834941788197542428517260564105825456201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (48372924810608204019975809364147779712241960481748587324759227809137682834941788197542428517260564105825456201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P00AtanP4 * (q11EdgeS002G023082P00AtanDown ^ 2)) = q11EdgeS002G023082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P00AtanDown ^ 2) 4 q11EdgeS002G023082P00AtanP4 q11EdgeS002G023082P00AtanP5 q11EdgeS002G023082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_205b70c717b17e12 : q11EdgeS002G023082P00AtanP6 = N3.frac (418333666263257076064094658074474400574162304464441983554094256167411438836318301127093664933199705845634486257831492859592862424241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G023082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P00AtanP6_exact : (q11EdgeS002G023082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G023082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G023082P00AtanP6 = N3.frac (418333666263257076064094658074474400574162304464441983554094256167411438836318301127093664933199705845634486257831492859592862424241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_205b70c717b17e12
  have hBridge2 : q11EdgeS002G023082P00AtanP5 = N3.frac (48372924810608204019975809364147779712241960481748587324759227809137682834941788197542428517260564105825456201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cea20463c18c3d55
  have hBridge3 : q11EdgeS002G023082P00AtanDown = N3.frac (92995136179) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92995136179 : Int) * (92995136179 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648095352950754720041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P00AtanDown ^ 2) = (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanDown) := pow_two q11EdgeS002G023082P00AtanDown
  have hBridge10 : (q11EdgeS002G023082P00AtanDown ^ 2) = N3.frac (8648095352950754720041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48372924810608204019975809364147779712241960481748587324759227809137682834941788197542428517260564105825456201 : Int) * (8648095352950754720041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (418333666263257076064094658074474400574162304464441983554094256167411438836318301127093664933199705845634486257831492859592862424241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P00AtanP5 * (q11EdgeS002G023082P00AtanDown ^ 2)) = N3.frac (418333666263257076064094658074474400574162304464441983554094256167411438836318301127093664933199705845634486257831492859592862424241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (418333666263257076064094658074474400574162304464441983554094256167411438836318301127093664933199705845634486257831492859592862424241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (418333666263257076064094658074474400574162304464441983554094256167411438836318301127093664933199705845634486257831492859592862424241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P00AtanP5 * (q11EdgeS002G023082P00AtanDown ^ 2)) = q11EdgeS002G023082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P00AtanDown ^ 2) 5 q11EdgeS002G023082P00AtanP5 q11EdgeS002G023082P00AtanP6 q11EdgeS002G023082P00AtanP5_exact hBridge19
def q11EdgeS002G023082P00AtanSeries : QI := ⟨((1185986307903891235188902174947911708992311264579906633828156256450574972058190975972950862207397913788040129760962529156515529839158420870201126872956259077391 : Rat) / (4095 * 2 ^ 520)), ((1185986307916699304390091482651226529130072069380894446702523600435755250268329006029965001044104278802956008578119510477941079578499019334359424784720917885681 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G023082P00AtanShifted : QI := ⟨((1185986307903891235188902174947911708992311264579906633828156256450574972058190975972950862207397913788040129760962529156515529839158420870201126872956259077391 : Rat) / (4095 * 2 ^ 520)), ((1185986307916699304390091482651226529130072069380894446702523600435755250268329006029965001044104278802956008578119510477941079578499019334359424784720917885681 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G023082P00AtanPositive : QI := ⟨((398494978706252788093120140093304701203955869951811702572058994648564692926774732649590927281238250260600038529510382648789931597164416233510171327470521649377124841743031187 : Rat) / (78105926513671875 * 2 ^ 520)), ((398494978706497082627259156697707280265366545272085742335245700960179632947122592026887873562227703935841901458633853381059325913403027144847324462081875675204937544201036909 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS002G023082P00AtanValue : QI := ⟨((408583622777 : Rat) / 274877906944), ((817167245555 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_67b2f11ff2e50b24 : q11EdgeS002G023082P00AtanSeries.lo = N3.frac (1185986307903891235188902174947911708992311264579906633828156256450574972058190975972950862207397913788040129760962529156515529839158420870201126872956259077391) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50a5ec3a54eca888 : q11EdgeS002G023082P00AtanSeries.hi = N3.frac (1185986307916699304390091482651226529130072069380894446702523600435755250268329006029965001044104278802956008578119510477941079578499019334359424784720917885681) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P00AtanSeries_exact : atser q11EdgeS002G023082P00AtanRatio = q11EdgeS002G023082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G023082P00AtanRatio q11EdgeS002G023082P00AtanDown q11EdgeS002G023082P00AtanUp q11EdgeS002G023082P00AtanH0 q11EdgeS002G023082P00AtanP6 q11EdgeS002G023082P00AtanSeries
    q11EdgeS002G023082P00AtanDown_exact q11EdgeS002G023082P00AtanUp_exact q11EdgeS002G023082P00AtanH0_exact q11EdgeS002G023082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P00AtanDown = N3.frac (92995136179) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G023082P00AtanUp = N3.frac (23248784045) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G023082P00AtanH0 = N3.frac (811477411168577048558652599255765424699479145147425963467414937756739720871004635490430464841403812118000095574490305572263) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9dd02832f125ea5
  have hBridge7 : q11EdgeS002G023082P00AtanP6 = N3.frac (418333666263257076064094658074474400574162304464441983554094256167411438836318301127093664933199705845634486257831492859592862424241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_205b70c717b17e12
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (92995136179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92995136179 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G023082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (92995136179 : Int) * (811477411168577048558652599255765424699479145147425963467414937756739720871004635490430464841403812118000095574490305572263 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (75463452357804198156365794136542219720807833253355384503972531165786819117457524569972837529256619145443149305084741205207920210203077 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanH0) = N3.frac (75463452357804198156365794136542219720807833253355384503972531165786819117457524569972837529256619145443149305084741205207920210203077) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (92995136179 : Int) * (418333666263257076064094658074474400574162304464441983554094256167411438836318301127093664933199705845634486257831492859592862424241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (38902996262411929852665844059982188805243619292519241923857873765290137376505749704304004556951103583317521402205743783712704367638703865715139 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanP6) = N3.frac (38902996262411929852665844059982188805243619292519241923857873765290137376505749704304004556951103583317521402205743783712704367638703865715139) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (38902996262411929852665844059982188805243619292519241923857873765290137376505749704304004556951103583317521402205743783712704367638703865715139 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (38902996262411929852665844059982188805243619292519241923857873765290137376505749704304004556951103583317521402205743783712704367638703865715139 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanP6) / (13 : Rat)) = N3.frac (38902996262411929852665844059982188805243619292519241923857873765290137376505749704304004556951103583317521402205743783712704367638703865715139) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((75463452357804198156365794136542219720807833253355384503972531165786819117457524569972837529256619145443149305084741205207920210203077 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (38902996262411929852665844059982188805243619292519241923857873765290137376505749704304004556951103583317521402205743783712704367638703865715139 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1185986307903891235188902174947911708992311264579906633828156256450574972058190975972950862207397913788040129760962529156515529839158420870201126872956259077391 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanH0) - ((q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanP6) / (13 : Rat))) = N3.frac (1185986307903891235188902174947911708992311264579906633828156256450574972058190975972950862207397913788040129760962529156515529839158420870201126872956259077391) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((75463452357804198156365794136542219720807833253355384503972531165786819117457524569972837529256619145443149305084741205207920210203077 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (38902996262411929852665844059982188805243619292519241923857873765290137376505749704304004556951103583317521402205743783712704367638703865715139 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1185986307903915744076547494463718888474069053358853937308310543572987002518663108759498060829711625310911008956220019194998919457742159873952739256391659614961 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanH0) + ((q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanP6) / (13 : Rat))) = N3.frac (1185986307903915744076547494463718888474069053358853937308310543572987002518663108759498060829711625310911008956220019194998919457742159873952739256391659614961) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23248784045 : Int) * 1099511627776 - (92995136179 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G023082P00AtanUp - q11EdgeS002G023082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((1185986307903915744076547494463718888474069053358853937308310543572987002518663108759498060829711625310911008956220019194998919457742159873952739256391659614961 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1185986307916699304390091482651226529130072069380894446702523600435755250268329006029965001044104278802956008578119510477941079578499019334359424784720917885681 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanH0) + ((q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G023082P00AtanUp - q11EdgeS002G023082P00AtanDown)) = N3.frac (1185986307916699304390091482651226529130072069380894446702523600435755250268329006029965001044104278802956008578119510477941079578499019334359424784720917885681) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G023082P00AtanSeries.lo = N3.frac (1185986307903891235188902174947911708992311264579906633828156256450574972058190975972950862207397913788040129760962529156515529839158420870201126872956259077391) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67b2f11ff2e50b24
  have hBridge52 : q11EdgeS002G023082P00AtanSeries.hi = N3.frac (1185986307916699304390091482651226529130072069380894446702523600435755250268329006029965001044104278802956008578119510477941079578499019334359424784720917885681) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50a5ec3a54eca888
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (1185986307903891235188902174947911708992311264579906633828156256450574972058190975972950862207397913788040129760962529156515529839158420870201126872956259077391 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1185986307903891235188902174947911708992311264579906633828156256450574972058190975972950862207397913788040129760962529156515529839158420870201126872956259077391 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanH0) - ((q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanP6) / (13 : Rat))) = q11EdgeS002G023082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (1185986307916699304390091482651226529130072069380894446702523600435755250268329006029965001044104278802956008578119510477941079578499019334359424784720917885681 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1185986307916699304390091482651226529130072069380894446702523600435755250268329006029965001044104278802956008578119510477941079578499019334359424784720917885681 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanH0) + ((q11EdgeS002G023082P00AtanDown * q11EdgeS002G023082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G023082P00AtanUp - q11EdgeS002G023082P00AtanDown)) = q11EdgeS002G023082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5051e6ca64d1f4d8 : q11EdgeS002G023082P00AtanShifted.lo = N3.frac (1185986307903891235188902174947911708992311264579906633828156256450574972058190975972950862207397913788040129760962529156515529839158420870201126872956259077391) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff61c82d13e09372 : q11EdgeS002G023082P00AtanShifted.hi = N3.frac (1185986307916699304390091482651226529130072069380894446702523600435755250268329006029965001044104278802956008578119510477941079578499019334359424784720917885681) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P00AtanShifted_exact : atanS q11EdgeS002G023082P00AtanReduced = q11EdgeS002G023082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G023082P00AtanReduced q11EdgeS002G023082P00AtanRatio q11EdgeS002G023082P00AtanIndex q11EdgeS002G023082P00AtanSeries q11EdgeS002G023082P00AtanShifted
    q11EdgeS002G023082P00AtanIndex_exact q11EdgeS002G023082P00AtanRatio_exact q11EdgeS002G023082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P00AtanSeries.lo = N3.frac (1185986307903891235188902174947911708992311264579906633828156256450574972058190975972950862207397913788040129760962529156515529839158420870201126872956259077391) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67b2f11ff2e50b24
  have hBridge5 : q11EdgeS002G023082P00AtanSeries.hi = N3.frac (1185986307916699304390091482651226529130072069380894446702523600435755250268329006029965001044104278802956008578119510477941079578499019334359424784720917885681) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50a5ec3a54eca888
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1185986307903891235188902174947911708992311264579906633828156256450574972058190975972950862207397913788040129760962529156515529839158420870201126872956259077391 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1185986307903891235188902174947911708992311264579906633828156256450574972058190975972950862207397913788040129760962529156515529839158420870201126872956259077391 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G023082P00AtanSeries.lo) = N3.frac (1185986307903891235188902174947911708992311264579906633828156256450574972058190975972950862207397913788040129760962529156515529839158420870201126872956259077391) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1185986307916699304390091482651226529130072069380894446702523600435755250268329006029965001044104278802956008578119510477941079578499019334359424784720917885681 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1185986307916699304390091482651226529130072069380894446702523600435755250268329006029965001044104278802956008578119510477941079578499019334359424784720917885681 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G023082P00AtanSeries.hi) = N3.frac (1185986307916699304390091482651226529130072069380894446702523600435755250268329006029965001044104278802956008578119510477941079578499019334359424784720917885681) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G023082P00AtanShifted.lo = N3.frac (1185986307903891235188902174947911708992311264579906633828156256450574972058190975972950862207397913788040129760962529156515529839158420870201126872956259077391) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5051e6ca64d1f4d8
  have hBridge17 : q11EdgeS002G023082P00AtanShifted.hi = N3.frac (1185986307916699304390091482651226529130072069380894446702523600435755250268329006029965001044104278802956008578119510477941079578499019334359424784720917885681) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff61c82d13e09372
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (1185986307903891235188902174947911708992311264579906633828156256450574972058190975972950862207397913788040129760962529156515529839158420870201126872956259077391 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1185986307903891235188902174947911708992311264579906633828156256450574972058190975972950862207397913788040129760962529156515529839158420870201126872956259077391 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G023082P00AtanSeries.lo) = q11EdgeS002G023082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (1185986307916699304390091482651226529130072069380894446702523600435755250268329006029965001044104278802956008578119510477941079578499019334359424784720917885681 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1185986307916699304390091482651226529130072069380894446702523600435755250268329006029965001044104278802956008578119510477941079578499019334359424784720917885681 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G023082P00AtanSeries.hi) = q11EdgeS002G023082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G023082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_44c3e7d99d5ce22c : q11EdgeS002G023082P00AtanPositive.lo = N3.frac (398494978706252788093120140093304701203955869951811702572058994648564692926774732649590927281238250260600038529510382648789931597164416233510171327470521649377124841743031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26fd895bbf1e725d : q11EdgeS002G023082P00AtanPositive.hi = N3.frac (398494978706497082627259156697707280265366545272085742335245700960179632947122592026887873562227703935841901458633853381059325913403027144847324462081875675204937544201036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P00AtanPositive_exact : atanP q11EdgeS002G023082P00AtanMagnitude = q11EdgeS002G023082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G023082P00AtanMagnitude q11EdgeS002G023082P00AtanReduced q11EdgeS002G023082P00AtanShifted q11EdgeS002G023082P00AtanPositive
    q11EdgeS002G023082P00AtanReduced_exact q11EdgeS002G023082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P00AtanMagnitude = N3.frac (3589779016876916185653) (303618424850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (303618424850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303618424849999999999 rfl
  have hInt7 : (1 : Int) * 303618424850000000000 < (3589779016876916185653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3286160592026916185652 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G023082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G023082P00AtanShifted.lo = N3.frac (1185986307903891235188902174947911708992311264579906633828156256450574972058190975972950862207397913788040129760962529156515529839158420870201126872956259077391) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5051e6ca64d1f4d8
  have hBridge24 : q11EdgeS002G023082P00AtanShifted.hi = N3.frac (1185986307916699304390091482651226529130072069380894446702523600435755250268329006029965001044104278802956008578119510477941079578499019334359424784720917885681) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff61c82d13e09372
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1185986307916699304390091482651226529130072069380894446702523600435755250268329006029965001044104278802956008578119510477941079578499019334359424784720917885681 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (398494978706252788093120140093304701203955869951811702572058994648564692926774732649590927281238250260600038529510382648789931597164416233510171327470521649377124841743031187 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082P00AtanShifted.hi) = N3.frac (398494978706252788093120140093304701203955869951811702572058994648564692926774732649590927281238250260600038529510382648789931597164416233510171327470521649377124841743031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1185986307903891235188902174947911708992311264579906633828156256450574972058190975972950862207397913788040129760962529156515529839158420870201126872956259077391 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (398494978706497082627259156697707280265366545272085742335245700960179632947122592026887873562227703935841901458633853381059325913403027144847324462081875675204937544201036909 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082P00AtanShifted.lo) = N3.frac (398494978706497082627259156697707280265366545272085742335245700960179632947122592026887873562227703935841901458633853381059325913403027144847324462081875675204937544201036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G023082P00AtanPositive.lo = N3.frac (398494978706252788093120140093304701203955869951811702572058994648564692926774732649590927281238250260600038529510382648789931597164416233510171327470521649377124841743031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44c3e7d99d5ce22c
  have hBridge46 : q11EdgeS002G023082P00AtanPositive.hi = N3.frac (398494978706497082627259156697707280265366545272085742335245700960179632947122592026887873562227703935841901458633853381059325913403027144847324462081875675204937544201036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26fd895bbf1e725d
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (398494978706252788093120140093304701203955869951811702572058994648564692926774732649590927281238250260600038529510382648789931597164416233510171327470521649377124841743031187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (398494978706252788093120140093304701203955869951811702572058994648564692926774732649590927281238250260600038529510382648789931597164416233510171327470521649377124841743031187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082P00AtanShifted.hi) = q11EdgeS002G023082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (398494978706497082627259156697707280265366545272085742335245700960179632947122592026887873562227703935841901458633853381059325913403027144847324462081875675204937544201036909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (398494978706497082627259156697707280265366545272085742335245700960179632947122592026887873562227703935841901458633853381059325913403027144847324462081875675204937544201036909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082P00AtanShifted.lo) = q11EdgeS002G023082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G023082P00AtanValue_exact : atanI q11EdgeS002G023082P00AtanArgument = q11EdgeS002G023082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G023082P00AtanArgument q11EdgeS002G023082P00AtanMagnitude q11EdgeS002G023082P00AtanPositive q11EdgeS002G023082P00AtanValue
    q11EdgeS002G023082P00AtanMagnitude_exact q11EdgeS002G023082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P00AtanArgument = N3.frac (3589779016876916185653) (303618424850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (303618424850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303618424849999999999 rfl
  have hInt7 : (0 : Int) * 303618424850000000000 ≤ (3589779016876916185653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3589779016876916185653 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G023082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082P00AtanPositive.lo = N3.frac (398494978706252788093120140093304701203955869951811702572058994648564692926774732649590927281238250260600038529510382648789931597164416233510171327470521649377124841743031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44c3e7d99d5ce22c
  have hBridge10 : q11EdgeS002G023082P00AtanPositive.hi = N3.frac (398494978706497082627259156697707280265366545272085742335245700960179632947122592026887873562227703935841901458633853381059325913403027144847324462081875675204937544201036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26fd895bbf1e725d
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1634334491108 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (398494978706252788093120140093304701203955869951811702572058994648564692926774732649590927281238250260600038529510382648789931597164416233510171327470521649377124841743031187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 210707613713988877726421725472936835987658377654287792384784307972874023712221739665386729002286224761403953359645975718194119399894147911703617981191876043646613522703450112 rfl
  have hInt13 : (398494978706252788093120140093304701203955869951811702572058994648564692926774732649590927281238250260600038529510382648789931597164416233510171327470521649377124841743031187 : Int) * 1099511627776 < ((1634334491108 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 57383077072705141427658510697243534578884605916639213873897255074199334213321106379553091559205325709253666070401194097460773911213865779363988428378018356353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS002G023082P00AtanPositive.lo) = N3.frac (1634334491108) 1099511627776 := root129_rdn_cert (1634334491108 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1634334491110 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (398494978706497082627259156697707280265366545272085742335245700960179632947122592026887873562227703935841901458633853381059325913403027144847324462081875675204937544201036909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 211221603815264607950913441126942353639054988500125803813898542019082091475590037945190602794921053989964955653815241095656818834214190002946721640971072016898041201645584383 rfl
  have hInt17 : (398494978706497082627259156697707280265366545272085742335245700960179632947122592026887873562227703935841901458633853381059325913403027144847324462081875675204937544201036909 : Int) * 1099511627776 ≤ (1634334491110 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 56869086971429411203166795043238016927487995070801202444783021027991266449952808099749217766570496480692663776231928719998074476893823688120884768598822383101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS002G023082P00AtanPositive.hi) = N3.frac (1634334491110) 1099511627776 := root129_rup_cert (1634334491110 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G023082P00AtanValue.lo = N3.frac (408583622777) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G023082P00AtanValue.hi = N3.frac (817167245555) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1634334491108 : Int) * 274877906944 = (408583622777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G023082P00AtanPositive.lo) = q11EdgeS002G023082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1634334491110 : Int) * 549755813888 = (817167245555 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G023082P00AtanPositive.hi) = q11EdgeS002G023082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G023082P00 : EV := ⟨⟨((-64574901051 : Rat) / 274877906944), ((-32287450525 : Rat) / 137438953472)⟩, ⟨((420299692307 : Rat) / 549755813888), ((840599384615 : Rat) / 1099511627776)⟩, ⟨((408583622777 : Rat) / 274877906944), ((817167245555 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G023082P00AtU_exact : edge q11EdgeS002G023082P00U q11EdgeS002G023082Y = q11EdgeS002G023082P00 := by
  refine q11Edge082_exact q11EdgeS002G023082P00U q11EdgeS002G023082Y q11EdgeS002G023082P00LogArgument q11EdgeS002G023082P00AtanArgument q11EdgeS002G023082P00LogValue q11EdgeS002G023082P00AtanValue q11EdgeS002G023082P00
    q11EdgeS002G023082P00LogArgument_exact q11EdgeS002G023082P00AtanArgument_exact q11EdgeS002G023082P00LogValue_exact q11EdgeS002G023082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P00U = N3.frac (10769337050630748556959) (5031641552646805205000) := rfl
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
  have hInt18 : (0 : Int) * 5031641552646805205000 ≤ (10769337050630748556959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10769337050630748556959 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G023082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006328310529361041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006328310529361040 rfl
  have hInt22 : (0 : Int) * 1006328310529361041 ≤ (182171054910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182171054910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G023082P00LogValue.lo = N3.frac (420299692307) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G023082P00LogValue.hi = N3.frac (840599384615) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (420299692307 : Int) * (549755813888 : Int) = (420299692307 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P00LogValue.lo) = N3.frac (420299692307) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (840599384615 : Int) * (1099511627776 : Int) = (840599384615 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P00LogValue.hi) = N3.frac (840599384615) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G023082P00AtanValue.lo = N3.frac (408583622777) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G023082P00AtanValue.hi = N3.frac (817167245555) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((420299692307 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-129456121581 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P00LogValue.lo) - (1 : Rat)) = N3.frac (-129456121581) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2766174196968024396077769687040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10769337050630748556959 : Int) * (-129456121581 : Int) * (2766174196968024396077769687040000 : Int) = (-1394156606573222137926724607632179 : Int) * 5031641552646805205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1394156606573222137926724607632179) (2766174196968024396077769687040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2161073591381269059435757568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (182171054910000000 : Int) * (408583622777 : Int) * (2161073591381269059435757568 : Int) = (581500856095590575664609375 : Int) * 1006328310529361041 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G023082Y * q11EdgeS002G023082P00AtanValue.lo) = N3.frac (581500856095590575664609375) (2161073591381269059435757568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2766174196968024396077769687040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2161073591381269059435757568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2766174196968024396077769687040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1394156606573222137926724607632179 : Int) * 2161073591381269059435757568 + (581500856095590575664609375 : Int) * 2766174196968024396077769687040000) * (2766174196968024396077769687040000 : Int) = (-649835510770866201076024607632179 : Int) * 2766174196968024396077769687040000 * 2161073591381269059435757568 := rfl
  have hBridge57 : ((q11EdgeS002G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P00AtanValue.lo)) = N3.frac (-649835510770866201076024607632179) (2766174196968024396077769687040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((840599384615 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-258912243161 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P00LogValue.hi) - (1 : Rat)) = N3.frac (-258912243161) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10769337050630748556959 : Int) * (-258912243161 : Int) * (5532348393936048792155539374080000 : Int) = (-2788313213135674938802818466707399 : Int) * 5031641552646805205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P00LogValue.hi) - (1 : Rat))) = N3.frac (-2788313213135674938802818466707399) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4322147182762538118871515136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (182171054910000000 : Int) * (817167245555 : Int) * (4322147182762538118871515136 : Int) = (1163001712192604362695703125 : Int) * 1006328310529361041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G023082Y * q11EdgeS002G023082P00AtanValue.hi) = N3.frac (1163001712192604362695703125) (4322147182762538118871515136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4322147182762538118871515136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2788313213135674938802818466707399 : Int) * 4322147182762538118871515136 + (1163001712192604362695703125 : Int) * 5532348393936048792155539374080000) * (5532348393936048792155539374080000 : Int) = (-1299671021529141354552318466707399 : Int) * 5532348393936048792155539374080000 * 4322147182762538118871515136 := rfl
  have hBridge77 : ((q11EdgeS002G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P00AtanValue.hi)) = N3.frac (-1299671021529141354552318466707399) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2766174196968024396077769687040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-258299604204 : Int) * 2766174196968024396077769687040000 ≤ (-649835510770866201076024607632179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1834761048102901100812102948356096 rfl
  have hInt80 : (-649835510770866201076024607632179 : Int) * 1099511627776 < ((-258299604204 : Int)+1) * 2766174196968024396077769687040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 931413148865123295265666738683903 rfl
  have hBridge81 : (rdn ((q11EdgeS002G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P00AtanValue.lo))) = N3.frac (-258299604204) 1099511627776 := root129_rdn_cert (-258299604204 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5532348393936048792155539374080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-258299604200 : Int)-1) * 5532348393936048792155539374080000 < (-1299671021529141354552318466707399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916480156182708870338540916965375 rfl
  have hInt84 : (-1299671021529141354552318466707399 : Int) * 1099511627776 ≤ (-258299604200 : Int) * 5532348393936048792155539374080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4615868237753339921816998457114624 rfl
  have hBridge85 : (rup ((q11EdgeS002G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P00AtanValue.hi))) = N3.frac (-258299604200) 1099511627776 := root129_rup_cert (-258299604200 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G023082P00.g.lo = N3.frac (-64574901051) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-258299604204 : Int) * 274877906944 = (-64574901051 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P00AtanValue.lo))) = q11EdgeS002G023082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G023082P00.g.hi = N3.frac (-32287450525) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-258299604200 : Int) * 137438953472 = (-32287450525 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P00AtanValue.hi))) = q11EdgeS002G023082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G023082P00.l.lo = N3.frac (420299692307) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (420299692307 : Int) * 549755813888 = (420299692307 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P00LogValue.lo) = q11EdgeS002G023082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G023082P00.l.hi = N3.frac (840599384615) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (840599384615 : Int) * 1099511627776 = (840599384615 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P00LogValue.hi) = q11EdgeS002G023082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G023082P00.a.lo = N3.frac (408583622777) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (408583622777 : Int) * 274877906944 = (408583622777 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G023082P00AtanValue.lo = q11EdgeS002G023082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G023082P00.a.hi = N3.frac (817167245555) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (817167245555 : Int) * 549755813888 = (817167245555 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G023082P00AtanValue.hi = q11EdgeS002G023082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G023082P00_exact : edge (q11EdgeS002G023082X - pinnedEdge 0) q11EdgeS002G023082Y = q11EdgeS002G023082P00 := by
  rw [q11EdgeS002G023082P00U_exact]
  exact q11EdgeS002G023082P00AtU_exact

end Li2Lean.P0.Q11Data
end
