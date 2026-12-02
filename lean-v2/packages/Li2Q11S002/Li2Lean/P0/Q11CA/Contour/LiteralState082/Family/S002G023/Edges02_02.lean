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
def q11EdgeS002G023082P02U : Rat := ((9511426662469047255709 : Rat) / 5031641552646805205000)
def q11EdgeS002G023082P02LogArgument : Rat := ((91296894486702635269299533954804144033092681 : Rat) / 25317416714321952595474113293215092025000000)
def q11EdgeS002G023082P02AtanArgument : Rat := ((9511426662469047255709 : Rat) / 910855274550000000000)
theorem q11EdgeS002G023082P02U_exact : q11EdgeS002G023082X - pinnedEdge 2 = q11EdgeS002G023082P02U := by
  have hBridge1 : q11EdgeS002G023082X = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027247438792449858209 : Int) * 32 - (16 : Int) * 5031641552646805205000) * (5031641552646805205000 : Int) = (9511426662469047255709 : Int) * 5031641552646805205000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G023082X - pinnedEdge 2) = N3.frac (9511426662469047255709) (5031641552646805205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G023082P02U = N3.frac (9511426662469047255709) (5031641552646805205000) := rfl
  have hInt9 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9511426662469047255709 : Int) * 5031641552646805205000 = (9511426662469047255709 : Int) * 5031641552646805205000 := rfl
  have hBridge12 : (q11EdgeS002G023082X - pinnedEdge 2) = q11EdgeS002G023082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G023082P02LogArgument_exact : q11EdgeS002G023082P02U ^ 2 + q11EdgeS002G023082Y ^ 2 = q11EdgeS002G023082P02LogArgument := by
  have hBridge1 : q11EdgeS002G023082P02U = N3.frac (9511426662469047255709) (5031641552646805205000) := rfl
  have hInt2 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9511426662469047255709 : Int) * (9511426662469047255709 : Int) * (25317416714321952595474113293215092025000000 : Int) = (90467237155527079391597033954804144033092681 : Int) * 5031641552646805205000 * 5031641552646805205000 := rfl
  have hBridge6 : (q11EdgeS002G023082P02U * q11EdgeS002G023082P02U) = N3.frac (90467237155527079391597033954804144033092681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P02U ^ 2) = (q11EdgeS002G023082P02U * q11EdgeS002G023082P02U) := pow_two q11EdgeS002G023082P02U
  have hBridge8 : (q11EdgeS002G023082P02U ^ 2) = N3.frac (90467237155527079391597033954804144033092681) (25317416714321952595474113293215092025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90467237155527079391597033954804144033092681 : Int) * 1012696668572878103818964531728603681 + (33186293247022235108100000000000000 : Int) * 25317416714321952595474113293215092025000000) * (25317416714321952595474113293215092025000000 : Int) = (91296894486702635269299533954804144033092681 : Int) * 25317416714321952595474113293215092025000000 * 1012696668572878103818964531728603681 := rfl
  have hBridge21 : ((q11EdgeS002G023082P02U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = N3.frac (91296894486702635269299533954804144033092681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G023082P02LogArgument = N3.frac (91296894486702635269299533954804144033092681) (25317416714321952595474113293215092025000000) := rfl
  have hInt23 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91296894486702635269299533954804144033092681 : Int) * 25317416714321952595474113293215092025000000 = (91296894486702635269299533954804144033092681 : Int) * 25317416714321952595474113293215092025000000 := rfl
  have hBridge26 : ((q11EdgeS002G023082P02U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = q11EdgeS002G023082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G023082P02AtanArgument_exact : q11EdgeS002G023082P02U / q11EdgeS002G023082Y = q11EdgeS002G023082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G023082P02U = N3.frac (9511426662469047255709) (5031641552646805205000) := rfl
  have hBridge2 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (182171054910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9511426662469047255709 : Int) * 1006328310529361041 * (910855274550000000000 : Int) = (9511426662469047255709 : Int) * 5031641552646805205000 * (182171054910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G023082P02U / q11EdgeS002G023082Y) = N3.frac (9511426662469047255709) (910855274550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G023082P02AtanArgument = N3.frac (9511426662469047255709) (910855274550000000000) := rfl
  have hInt10 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9511426662469047255709 : Int) * 910855274550000000000 = (9511426662469047255709 : Int) * 910855274550000000000 := rfl
  have hBridge13 : (q11EdgeS002G023082P02U / q11EdgeS002G023082Y) = q11EdgeS002G023082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G023082P02LogK : Int := 2
def q11EdgeS002G023082P02LogDown : Rat := ((991234593567 : Rat) / 1099511627776)
def q11EdgeS002G023082P02LogUp : Rat := ((30976081049 : Rat) / 34359738368)
def q11EdgeS002G023082P02LogY : Rat := ((-108277034209 : Rat) / 2090746221343)
theorem q11EdgeS002G023082P02LogK_exact : logRed q11EdgeS002G023082P02LogArgument = q11EdgeS002G023082P02LogK := by
  have hBridge1 : q11EdgeS002G023082P02LogArgument = N3.frac (91296894486702635269299533954804144033092681) (25317416714321952595474113293215092025000000) := rfl
  have hInt2 : (25317416714321952595474113293215092025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11432520124071681469293103088839676576617721 : Int) * 91296894486702635269299533954804144033092681 + (-41226701573151812051202089065153634430773692 : Int) * 25317416714321952595474113293215092025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G023082P02LogArgument.num = (91296894486702635269299533954804144033092681 : Int) ∧ q11EdgeS002G023082P02LogArgument.den = (25317416714321952595474113293215092025000000 : Nat) := N3.canonical hInt2 (11432520124071681469293103088839676576617721) (-41226701573151812051202089065153634430773692) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91296894486702635269299533954804144033092681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91296894486702635269299533954804144033092681 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91296894486702635269299533954804144033092681 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (91296894486702635269299533954804144033092681 : Int) * 1 * (101269666857287810381896453172860368100000000 : Int) = (91296894486702635269299533954804144033092681 : Int) * 25317416714321952595474113293215092025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G023082P02LogArgument / pow2z (2 : Int)) = N3.frac (91296894486702635269299533954804144033092681) (101269666857287810381896453172860368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (91296894486702635269299533954804144033092681 : Int) * 3 ≤ (4 : Int) * 101269666857287810381896453172860368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131187983969043335719687210827029040300721957 rfl
  have hBridge42 : (q11EdgeS002G023082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101269666857287810381896453172860368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101269666857287810381896453172860368099999999 rfl
  have hInt45 : (2 : Int) * 101269666857287810381896453172860368100000000 ≤ (91296894486702635269299533954804144033092681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71351349745532285044105695518691695899278043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G023082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G023082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G023082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91296894486702635269299533954804144033092681 : Int) - (Nat.log2 25317416714321952595474113293215092025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G023082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G023082P02LogDown_exact : rdn (q11EdgeS002G023082P02LogArgument / pow2z q11EdgeS002G023082P02LogK) = q11EdgeS002G023082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G023082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G023082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P02LogArgument = N3.frac (91296894486702635269299533954804144033092681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101269666857287810381896453172860368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91296894486702635269299533954804144033092681 : Int) * 1 * (101269666857287810381896453172860368100000000 : Int) = (91296894486702635269299533954804144033092681 : Int) * 25317416714321952595474113293215092025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P02LogArgument / pow2z q11EdgeS002G023082P02LogK) = N3.frac (91296894486702635269299533954804144033092681) (101269666857287810381896453172860368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101269666857287810381896453172860368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (991234593567 : Int) * 101269666857287810381896453172860368100000000 ≤ (91296894486702635269299533954804144033092681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18961575973864882485792652650579285081907456 rfl
  have hInt18 : (91296894486702635269299533954804144033092681 : Int) * 1099511627776 < ((991234593567 : Int)+1) * 101269666857287810381896453172860368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82308090883422927896103800522281083018092543 rfl
  have hBridge19 : (rdn (q11EdgeS002G023082P02LogArgument / pow2z q11EdgeS002G023082P02LogK)) = N3.frac (991234593567) 1099511627776 := root129_rdn_cert (991234593567 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082P02LogDown = N3.frac (991234593567) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991234593567 : Int) * 1099511627776 = (991234593567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G023082P02LogArgument / pow2z q11EdgeS002G023082P02LogK)) = q11EdgeS002G023082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082P02LogUp_exact : rup (q11EdgeS002G023082P02LogArgument / pow2z q11EdgeS002G023082P02LogK) = q11EdgeS002G023082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G023082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G023082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P02LogArgument = N3.frac (91296894486702635269299533954804144033092681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101269666857287810381896453172860368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91296894486702635269299533954804144033092681 : Int) * 1 * (101269666857287810381896453172860368100000000 : Int) = (91296894486702635269299533954804144033092681 : Int) * 25317416714321952595474113293215092025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P02LogArgument / pow2z q11EdgeS002G023082P02LogK) = N3.frac (91296894486702635269299533954804144033092681) (101269666857287810381896453172860368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101269666857287810381896453172860368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((991234593568 : Int)-1) * 101269666857287810381896453172860368100000000 < (91296894486702635269299533954804144033092681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18961575973864882485792652650579285081907455 rfl
  have hInt18 : (91296894486702635269299533954804144033092681 : Int) * 1099511627776 ≤ (991234593568 : Int) * 101269666857287810381896453172860368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82308090883422927896103800522281083018092544 rfl
  have hBridge19 : (rup (q11EdgeS002G023082P02LogArgument / pow2z q11EdgeS002G023082P02LogK)) = N3.frac (991234593568) 1099511627776 := root129_rup_cert (991234593568 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082P02LogUp = N3.frac (30976081049) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991234593568 : Int) * 34359738368 = (30976081049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G023082P02LogArgument / pow2z q11EdgeS002G023082P02LogK)) = q11EdgeS002G023082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082P02LogY_exact : logCoordinate q11EdgeS002G023082P02LogDown = q11EdgeS002G023082P02LogY := by
  have hBridge1 : q11EdgeS002G023082P02LogDown = N3.frac (991234593567) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((991234593567 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-108277034209 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G023082P02LogDown - (1 : Rat)) = N3.frac (-108277034209) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((991234593567 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2090746221343 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G023082P02LogDown + (1 : Rat)) = N3.frac (2090746221343) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-108277034209 : Int) * 1099511627776 * (2090746221343 : Int) = (-108277034209 : Int) * 1099511627776 * (2090746221343 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G023082P02LogDown - (1 : Rat)) / (q11EdgeS002G023082P02LogDown + (1 : Rat))) = N3.frac (-108277034209) (2090746221343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G023082P02LogDown = ((q11EdgeS002G023082P02LogDown - (1 : Rat)) / (q11EdgeS002G023082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G023082P02LogDown = N3.frac (-108277034209) (2090746221343) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G023082P02LogY = N3.frac (-108277034209) (2090746221343) := rfl
  have hInt23 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-108277034209 : Int) * 2090746221343 = (-108277034209 : Int) * 2090746221343 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G023082P02LogDown = q11EdgeS002G023082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G023082P02LogH0 : Rat := ((5534841209078187112582248960638943985392418852052316380199718348405700069728944137144785691863364232646544040544718222525930092 : Rat) / 5529889388338435190328805907954753454956598109103829841270928739489114287135894390770107960743752167954473915152951751525107785)
def q11EdgeS002G023082P02LogH1 : Rat := ((422369171004500074249155162085414861222607913647931156610963237731041438609072842657910918496786821347 : Rat) / 1265067804720107250624583318999721824133456848732716726217466144814737507735296651747944505062608739465)
def q11EdgeS002G023082P02LogH2 : Rat := ((57992803472294342621977138419202734819652448170831356594692269506744564334432 : Rat) / 289408419979304913215081092557504540756879769427721037636299553150084363075785)
def q11EdgeS002G023082P02LogH3 : Rat := ((1895603399648252293217330164663848414711115494489455 : Rat) / 13241540610299349338191458296901518196982530309514293)
def q11EdgeS002G023082P02LogH4 : Rat := ((48188932627894232842261268 : Rat) / 432750756443943242123641251)
def q11EdgeS002G023082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082P02LogP1 : Rat := ((11723916137096956255681 : Rat) / 4371219762060032748723649)
def q11EdgeS002G023082P02LogP2 : Rat := ((137450209589682416790132548164109679444773761 : Rat) / 19107562208224169319179593502022392780638571875201)
def q11EdgeS002G023082P02LogP3 : Rat := ((1611454730255836492575379010292029293738159762130055691890715986241 : Rat) / 83523353529380927334799738111833922296357797814638106099942150981265328449)
def q11EdgeS002G023082P02LogP4 : Rat := ((18892560116247624210583008437170480024820879010600660289029773012412455488489136474085121 : Rat) / 365098933541156493686748432611752330197245843790105837292198021591554836287242900937357721518790401)
def q11EdgeS002G023082P02LogP5 : Rat := ((221494790417949869259465586529820233335142145252377711596990203822040082232904860478692816871869876822233822401 : Rat) / 1595927673402145798074691459727201574302048516335881628072418106634665017932437053613306770777417653089314261227403102893249)
def q11EdgeS002G023082P02LogP6 : Rat := ((2596786347663910752199861086288890532843984205987358111808653864898918257382982307787884049434020883045676517228014463207277301310081 : Rat) / 6976150584793949410747821647097036892757133472685593448829956966781916646855566493109562242817872424738661159130624551084589442180095516123848745601)
theorem q11EdgeS002G023082P02LogH6_exact : hsum (q11EdgeS002G023082P02LogY ^ 2) 6 0 = q11EdgeS002G023082P02LogH6 := by
  have hBridge1 : q11EdgeS002G023082P02LogY = N3.frac (-108277034209) (2090746221343) := rfl
  have hInt2 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108277034209 : Int) * (-108277034209 : Int) * (4371219762060032748723649 : Int) = (11723916137096956255681 : Int) * 2090746221343 * 2090746221343 := rfl
  have hBridge6 : (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) = N3.frac (11723916137096956255681) (4371219762060032748723649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P02LogY ^ 2) = (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) := pow_two q11EdgeS002G023082P02LogY
  have hBridge8 : (q11EdgeS002G023082P02LogY ^ 2) = N3.frac (11723916137096956255681) (4371219762060032748723649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G023082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G023082P02LogH5_exact : hsum (q11EdgeS002G023082P02LogY ^ 2) 5 1 = q11EdgeS002G023082P02LogH5 := by
  have hBridge1 : q11EdgeS002G023082P02LogY = N3.frac (-108277034209) (2090746221343) := rfl
  have hInt2 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108277034209 : Int) * (-108277034209 : Int) * (4371219762060032748723649 : Int) = (11723916137096956255681 : Int) * 2090746221343 * 2090746221343 := rfl
  have hBridge6 : (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) = N3.frac (11723916137096956255681) (4371219762060032748723649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P02LogY ^ 2) = (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) := pow_two q11EdgeS002G023082P02LogY
  have hBridge8 : (q11EdgeS002G023082P02LogY ^ 2) = N3.frac (11723916137096956255681) (4371219762060032748723649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11723916137096956255681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4371219762060032748723649 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G023082P02LogY ^ 2) * q11EdgeS002G023082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082P02LogY ^ 2) * q11EdgeS002G023082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082P02LogY ^ 2) * q11EdgeS002G023082P02LogH6)) = q11EdgeS002G023082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P02LogY ^ 2) 5 0 q11EdgeS002G023082P02LogH6 q11EdgeS002G023082P02LogH5 q11EdgeS002G023082P02LogH6_exact hBridge32
theorem q11EdgeS002G023082P02LogH4_exact : hsum (q11EdgeS002G023082P02LogY ^ 2) 4 2 = q11EdgeS002G023082P02LogH4 := by
  have hBridge1 : q11EdgeS002G023082P02LogY = N3.frac (-108277034209) (2090746221343) := rfl
  have hInt2 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108277034209 : Int) * (-108277034209 : Int) * (4371219762060032748723649 : Int) = (11723916137096956255681 : Int) * 2090746221343 * 2090746221343 := rfl
  have hBridge6 : (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) = N3.frac (11723916137096956255681) (4371219762060032748723649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P02LogY ^ 2) = (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) := pow_two q11EdgeS002G023082P02LogY
  have hBridge8 : (q11EdgeS002G023082P02LogY ^ 2) = N3.frac (11723916137096956255681) (4371219762060032748723649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P02LogH4 = N3.frac (48188932627894232842261268) (432750756443943242123641251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48083417382660360235960139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11723916137096956255681 : Int) * (1 : Int) * (48083417382660360235960139 : Int) = (11723916137096956255681 : Int) * 4371219762060032748723649 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G023082P02LogY ^ 2) * q11EdgeS002G023082P02LogH5) = N3.frac (11723916137096956255681) (48083417382660360235960139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48083417382660360235960139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (432750756443943242123641251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48083417382660360235960139 + (11723916137096956255681 : Int) * 9) * (432750756443943242123641251 : Int) = (48188932627894232842261268 : Int) * 9 * 48083417382660360235960139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082P02LogY ^ 2) * q11EdgeS002G023082P02LogH5)) = N3.frac (48188932627894232842261268) (432750756443943242123641251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (432750756443943242123641251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (432750756443943242123641251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48188932627894232842261268 : Int) * 432750756443943242123641251 = (48188932627894232842261268 : Int) * 432750756443943242123641251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082P02LogY ^ 2) * q11EdgeS002G023082P02LogH5)) = q11EdgeS002G023082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P02LogY ^ 2) 4 1 q11EdgeS002G023082P02LogH5 q11EdgeS002G023082P02LogH4 q11EdgeS002G023082P02LogH5_exact hBridge32
theorem q11EdgeS002G023082P02LogH3_exact : hsum (q11EdgeS002G023082P02LogY ^ 2) 3 3 = q11EdgeS002G023082P02LogH3 := by
  have hBridge1 : q11EdgeS002G023082P02LogY = N3.frac (-108277034209) (2090746221343) := rfl
  have hInt2 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108277034209 : Int) * (-108277034209 : Int) * (4371219762060032748723649 : Int) = (11723916137096956255681 : Int) * 2090746221343 * 2090746221343 := rfl
  have hBridge6 : (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) = N3.frac (11723916137096956255681) (4371219762060032748723649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P02LogY ^ 2) = (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) := pow_two q11EdgeS002G023082P02LogY
  have hBridge8 : (q11EdgeS002G023082P02LogY ^ 2) = N3.frac (11723916137096956255681) (4371219762060032748723649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P02LogH3 = N3.frac (1895603399648252293217330164663848414711115494489455) (13241540610299349338191458296901518196982530309514293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P02LogH4 = N3.frac (48188932627894232842261268) (432750756443943242123641251) := rfl
  have hInt19 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (432750756443943242123641251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1891648658614192762598779756700216885283218615644899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11723916137096956255681 : Int) * (48188932627894232842261268 : Int) * (1891648658614192762598779756700216885283218615644899 : Int) = (564963004865647231221486851947361346842411263508 : Int) * 4371219762060032748723649 * 432750756443943242123641251 := rfl
  have hBridge23 : ((q11EdgeS002G023082P02LogY ^ 2) * q11EdgeS002G023082P02LogH4) = N3.frac (564963004865647231221486851947361346842411263508) (1891648658614192762598779756700216885283218615644899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1891648658614192762598779756700216885283218615644899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13241540610299349338191458296901518196982530309514293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1891648658614192762598779756700216885283218615644899 + (564963004865647231221486851947361346842411263508 : Int) * 7) * (13241540610299349338191458296901518196982530309514293 : Int) = (1895603399648252293217330164663848414711115494489455 : Int) * 7 * 1891648658614192762598779756700216885283218615644899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082P02LogY ^ 2) * q11EdgeS002G023082P02LogH4)) = N3.frac (1895603399648252293217330164663848414711115494489455) (13241540610299349338191458296901518196982530309514293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13241540610299349338191458296901518196982530309514293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13241540610299349338191458296901518196982530309514293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1895603399648252293217330164663848414711115494489455 : Int) * 13241540610299349338191458296901518196982530309514293 = (1895603399648252293217330164663848414711115494489455 : Int) * 13241540610299349338191458296901518196982530309514293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082P02LogY ^ 2) * q11EdgeS002G023082P02LogH4)) = q11EdgeS002G023082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P02LogY ^ 2) 3 2 q11EdgeS002G023082P02LogH4 q11EdgeS002G023082P02LogH3 q11EdgeS002G023082P02LogH4_exact hBridge32
theorem q11EdgeS002G023082P02LogH2_exact : hsum (q11EdgeS002G023082P02LogY ^ 2) 2 4 = q11EdgeS002G023082P02LogH2 := by
  have hBridge1 : q11EdgeS002G023082P02LogY = N3.frac (-108277034209) (2090746221343) := rfl
  have hInt2 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108277034209 : Int) * (-108277034209 : Int) * (4371219762060032748723649 : Int) = (11723916137096956255681 : Int) * 2090746221343 * 2090746221343 := rfl
  have hBridge6 : (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) = N3.frac (11723916137096956255681) (4371219762060032748723649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P02LogY ^ 2) = (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) := pow_two q11EdgeS002G023082P02LogY
  have hBridge8 : (q11EdgeS002G023082P02LogY ^ 2) = N3.frac (11723916137096956255681) (4371219762060032748723649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P02LogH2 = N3.frac (57992803472294342621977138419202734819652448170831356594692269506744564334432) (289408419979304913215081092557504540756879769427721037636299553150084363075785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P02LogH3 = N3.frac (1895603399648252293217330164663848414711115494489455) (13241540610299349338191458296901518196982530309514293) := rfl
  have hInt19 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13241540610299349338191458296901518196982530309514293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57881683995860982643016218511500908151375953885544207527259910630016872615157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11723916137096956255681 : Int) * (1895603399648252293217330164663848414711115494489455 : Int) * (57881683995860982643016218511500908151375953885544207527259910630016872615157 : Int) = (22223895286671995792183981540365333655298857057429813486471775345538343855 : Int) * 4371219762060032748723649 * 13241540610299349338191458296901518196982530309514293 := rfl
  have hBridge23 : ((q11EdgeS002G023082P02LogY ^ 2) * q11EdgeS002G023082P02LogH3) = N3.frac (22223895286671995792183981540365333655298857057429813486471775345538343855) (57881683995860982643016218511500908151375953885544207527259910630016872615157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57881683995860982643016218511500908151375953885544207527259910630016872615157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (289408419979304913215081092557504540756879769427721037636299553150084363075785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57881683995860982643016218511500908151375953885544207527259910630016872615157 + (22223895286671995792183981540365333655298857057429813486471775345538343855 : Int) * 5) * (289408419979304913215081092557504540756879769427721037636299553150084363075785 : Int) = (57992803472294342621977138419202734819652448170831356594692269506744564334432 : Int) * 5 * 57881683995860982643016218511500908151375953885544207527259910630016872615157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082P02LogY ^ 2) * q11EdgeS002G023082P02LogH3)) = N3.frac (57992803472294342621977138419202734819652448170831356594692269506744564334432) (289408419979304913215081092557504540756879769427721037636299553150084363075785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (289408419979304913215081092557504540756879769427721037636299553150084363075785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (289408419979304913215081092557504540756879769427721037636299553150084363075785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57992803472294342621977138419202734819652448170831356594692269506744564334432 : Int) * 289408419979304913215081092557504540756879769427721037636299553150084363075785 = (57992803472294342621977138419202734819652448170831356594692269506744564334432 : Int) * 289408419979304913215081092557504540756879769427721037636299553150084363075785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082P02LogY ^ 2) * q11EdgeS002G023082P02LogH3)) = q11EdgeS002G023082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P02LogY ^ 2) 2 3 q11EdgeS002G023082P02LogH3 q11EdgeS002G023082P02LogH2 q11EdgeS002G023082P02LogH3_exact hBridge32
theorem q11EdgeS002G023082P02LogH1_exact : hsum (q11EdgeS002G023082P02LogY ^ 2) 1 5 = q11EdgeS002G023082P02LogH1 := by
  have hBridge1 : q11EdgeS002G023082P02LogY = N3.frac (-108277034209) (2090746221343) := rfl
  have hInt2 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108277034209 : Int) * (-108277034209 : Int) * (4371219762060032748723649 : Int) = (11723916137096956255681 : Int) * 2090746221343 * 2090746221343 := rfl
  have hBridge6 : (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) = N3.frac (11723916137096956255681) (4371219762060032748723649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P02LogY ^ 2) = (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) := pow_two q11EdgeS002G023082P02LogY
  have hBridge8 : (q11EdgeS002G023082P02LogY ^ 2) = N3.frac (11723916137096956255681) (4371219762060032748723649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P02LogH1 = N3.frac (422369171004500074249155162085414861222607913647931156610963237731041438609072842657910918496786821347) (1265067804720107250624583318999721824133456848732716726217466144814737507735296651747944505062608739465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P02LogH2 = N3.frac (57992803472294342621977138419202734819652448170831356594692269506744564334432) (289408419979304913215081092557504540756879769427721037636299553150084363075785) := rfl
  have hInt19 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (289408419979304913215081092557504540756879769427721037636299553150084363075785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1265067804720107250624583318999721824133456848732716726217466144814737507735296651747944505062608739465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11723916137096956255681 : Int) * (57992803472294342621977138419202734819652448170831356594692269506744564334432 : Int) * (1265067804720107250624583318999721824133456848732716726217466144814737507735296651747944505062608739465 : Int) = (679902764464324040960722418840919844788964070358914538474522792795602697307292075262750142583908192 : Int) * 4371219762060032748723649 * 289408419979304913215081092557504540756879769427721037636299553150084363075785 := rfl
  have hBridge23 : ((q11EdgeS002G023082P02LogY ^ 2) * q11EdgeS002G023082P02LogH2) = N3.frac (679902764464324040960722418840919844788964070358914538474522792795602697307292075262750142583908192) (1265067804720107250624583318999721824133456848732716726217466144814737507735296651747944505062608739465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1265067804720107250624583318999721824133456848732716726217466144814737507735296651747944505062608739465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1265067804720107250624583318999721824133456848732716726217466144814737507735296651747944505062608739465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1265067804720107250624583318999721824133456848732716726217466144814737507735296651747944505062608739465 + (679902764464324040960722418840919844788964070358914538474522792795602697307292075262750142583908192 : Int) * 3) * (1265067804720107250624583318999721824133456848732716726217466144814737507735296651747944505062608739465 : Int) = (422369171004500074249155162085414861222607913647931156610963237731041438609072842657910918496786821347 : Int) * 3 * 1265067804720107250624583318999721824133456848732716726217466144814737507735296651747944505062608739465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082P02LogY ^ 2) * q11EdgeS002G023082P02LogH2)) = N3.frac (422369171004500074249155162085414861222607913647931156610963237731041438609072842657910918496786821347) (1265067804720107250624583318999721824133456848732716726217466144814737507735296651747944505062608739465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1265067804720107250624583318999721824133456848732716726217466144814737507735296651747944505062608739465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1265067804720107250624583318999721824133456848732716726217466144814737507735296651747944505062608739465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (422369171004500074249155162085414861222607913647931156610963237731041438609072842657910918496786821347 : Int) * 1265067804720107250624583318999721824133456848732716726217466144814737507735296651747944505062608739465 = (422369171004500074249155162085414861222607913647931156610963237731041438609072842657910918496786821347 : Int) * 1265067804720107250624583318999721824133456848732716726217466144814737507735296651747944505062608739465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082P02LogY ^ 2) * q11EdgeS002G023082P02LogH2)) = q11EdgeS002G023082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P02LogY ^ 2) 1 4 q11EdgeS002G023082P02LogH2 q11EdgeS002G023082P02LogH1 q11EdgeS002G023082P02LogH2_exact hBridge32
theorem q11EdgeS002G023082P02LogH0_exact : hsum (q11EdgeS002G023082P02LogY ^ 2) 0 6 = q11EdgeS002G023082P02LogH0 := by
  have hBridge1 : q11EdgeS002G023082P02LogY = N3.frac (-108277034209) (2090746221343) := rfl
  have hInt2 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108277034209 : Int) * (-108277034209 : Int) * (4371219762060032748723649 : Int) = (11723916137096956255681 : Int) * 2090746221343 * 2090746221343 := rfl
  have hBridge6 : (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) = N3.frac (11723916137096956255681) (4371219762060032748723649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P02LogY ^ 2) = (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) := pow_two q11EdgeS002G023082P02LogY
  have hBridge8 : (q11EdgeS002G023082P02LogY ^ 2) = N3.frac (11723916137096956255681) (4371219762060032748723649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P02LogH0 = N3.frac (5534841209078187112582248960638943985392418852052316380199718348405700069728944137144785691863364232646544040544718222525930092) (5529889388338435190328805907954753454956598109103829841270928739489114287135894390770107960743752167954473915152951751525107785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P02LogH1 = N3.frac (422369171004500074249155162085414861222607913647931156610963237731041438609072842657910918496786821347) (1265067804720107250624583318999721824133456848732716726217466144814737507735296651747944505062608739465) := rfl
  have hInt19 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1265067804720107250624583318999721824133456848732716726217466144814737507735296651747944505062608739465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5529889388338435190328805907954753454956598109103829841270928739489114287135894390770107960743752167954473915152951751525107785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11723916137096956255681 : Int) * (422369171004500074249155162085414861222607913647931156610963237731041438609072842657910918496786821347 : Int) * (5529889388338435190328805907954753454956598109103829841270928739489114287135894390770107960743752167954473915152951751525107785 : Int) = (4951820739751922253443052684190530435820742948486538928789608916585782593049746374677731119612064692070125391766471000822307 : Int) * 4371219762060032748723649 * 1265067804720107250624583318999721824133456848732716726217466144814737507735296651747944505062608739465 := rfl
  have hBridge23 : ((q11EdgeS002G023082P02LogY ^ 2) * q11EdgeS002G023082P02LogH1) = N3.frac (4951820739751922253443052684190530435820742948486538928789608916585782593049746374677731119612064692070125391766471000822307) (5529889388338435190328805907954753454956598109103829841270928739489114287135894390770107960743752167954473915152951751525107785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5529889388338435190328805907954753454956598109103829841270928739489114287135894390770107960743752167954473915152951751525107785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5529889388338435190328805907954753454956598109103829841270928739489114287135894390770107960743752167954473915152951751525107785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5529889388338435190328805907954753454956598109103829841270928739489114287135894390770107960743752167954473915152951751525107785 + (4951820739751922253443052684190530435820742948486538928789608916585782593049746374677731119612064692070125391766471000822307 : Int) * 1) * (5529889388338435190328805907954753454956598109103829841270928739489114287135894390770107960743752167954473915152951751525107785 : Int) = (5534841209078187112582248960638943985392418852052316380199718348405700069728944137144785691863364232646544040544718222525930092 : Int) * 1 * 5529889388338435190328805907954753454956598109103829841270928739489114287135894390770107960743752167954473915152951751525107785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082P02LogY ^ 2) * q11EdgeS002G023082P02LogH1)) = N3.frac (5534841209078187112582248960638943985392418852052316380199718348405700069728944137144785691863364232646544040544718222525930092) (5529889388338435190328805907954753454956598109103829841270928739489114287135894390770107960743752167954473915152951751525107785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5529889388338435190328805907954753454956598109103829841270928739489114287135894390770107960743752167954473915152951751525107785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5529889388338435190328805907954753454956598109103829841270928739489114287135894390770107960743752167954473915152951751525107785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5534841209078187112582248960638943985392418852052316380199718348405700069728944137144785691863364232646544040544718222525930092 : Int) * 5529889388338435190328805907954753454956598109103829841270928739489114287135894390770107960743752167954473915152951751525107785 = (5534841209078187112582248960638943985392418852052316380199718348405700069728944137144785691863364232646544040544718222525930092 : Int) * 5529889388338435190328805907954753454956598109103829841270928739489114287135894390770107960743752167954473915152951751525107785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082P02LogY ^ 2) * q11EdgeS002G023082P02LogH1)) = q11EdgeS002G023082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P02LogY ^ 2) 0 5 q11EdgeS002G023082P02LogH1 q11EdgeS002G023082P02LogH0 q11EdgeS002G023082P02LogH1_exact hBridge32
theorem q11EdgeS002G023082P02LogP0_exact : (q11EdgeS002G023082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G023082P02LogP0 := by
  have hBridge1 : q11EdgeS002G023082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G023082P02LogP1_exact : (q11EdgeS002G023082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G023082P02LogP1 := by
  have hBridge1 : q11EdgeS002G023082P02LogP1 = N3.frac (11723916137096956255681) (4371219762060032748723649) := rfl
  have hBridge2 : q11EdgeS002G023082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082P02LogY = N3.frac (-108277034209) (2090746221343) := rfl
  have hInt4 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108277034209 : Int) * (-108277034209 : Int) * (4371219762060032748723649 : Int) = (11723916137096956255681 : Int) * 2090746221343 * 2090746221343 := rfl
  have hBridge8 : (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) = N3.frac (11723916137096956255681) (4371219762060032748723649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P02LogY ^ 2) = (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) := pow_two q11EdgeS002G023082P02LogY
  have hBridge10 : (q11EdgeS002G023082P02LogY ^ 2) = N3.frac (11723916137096956255681) (4371219762060032748723649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11723916137096956255681 : Int) * (4371219762060032748723649 : Int) = (11723916137096956255681 : Int) * 1 * 4371219762060032748723649 := rfl
  have hBridge15 : (q11EdgeS002G023082P02LogP0 * (q11EdgeS002G023082P02LogY ^ 2)) = N3.frac (11723916137096956255681) (4371219762060032748723649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11723916137096956255681 : Int) * 4371219762060032748723649 = (11723916137096956255681 : Int) * 4371219762060032748723649 := rfl
  have hBridge19 : (q11EdgeS002G023082P02LogP0 * (q11EdgeS002G023082P02LogY ^ 2)) = q11EdgeS002G023082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P02LogY ^ 2) 0 q11EdgeS002G023082P02LogP0 q11EdgeS002G023082P02LogP1 q11EdgeS002G023082P02LogP0_exact hBridge19
theorem q11EdgeS002G023082P02LogP2_exact : (q11EdgeS002G023082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G023082P02LogP2 := by
  have hBridge1 : q11EdgeS002G023082P02LogP2 = N3.frac (137450209589682416790132548164109679444773761) (19107562208224169319179593502022392780638571875201) := rfl
  have hBridge2 : q11EdgeS002G023082P02LogP1 = N3.frac (11723916137096956255681) (4371219762060032748723649) := rfl
  have hBridge3 : q11EdgeS002G023082P02LogY = N3.frac (-108277034209) (2090746221343) := rfl
  have hInt4 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108277034209 : Int) * (-108277034209 : Int) * (4371219762060032748723649 : Int) = (11723916137096956255681 : Int) * 2090746221343 * 2090746221343 := rfl
  have hBridge8 : (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) = N3.frac (11723916137096956255681) (4371219762060032748723649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P02LogY ^ 2) = (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) := pow_two q11EdgeS002G023082P02LogY
  have hBridge10 : (q11EdgeS002G023082P02LogY ^ 2) = N3.frac (11723916137096956255681) (4371219762060032748723649) := hBridge9.trans hBridge8
  have hInt11 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19107562208224169319179593502022392780638571875201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11723916137096956255681 : Int) * (11723916137096956255681 : Int) * (19107562208224169319179593502022392780638571875201 : Int) = (137450209589682416790132548164109679444773761 : Int) * 4371219762060032748723649 * 4371219762060032748723649 := rfl
  have hBridge15 : (q11EdgeS002G023082P02LogP1 * (q11EdgeS002G023082P02LogY ^ 2)) = N3.frac (137450209589682416790132548164109679444773761) (19107562208224169319179593502022392780638571875201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19107562208224169319179593502022392780638571875201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19107562208224169319179593502022392780638571875201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137450209589682416790132548164109679444773761 : Int) * 19107562208224169319179593502022392780638571875201 = (137450209589682416790132548164109679444773761 : Int) * 19107562208224169319179593502022392780638571875201 := rfl
  have hBridge19 : (q11EdgeS002G023082P02LogP1 * (q11EdgeS002G023082P02LogY ^ 2)) = q11EdgeS002G023082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P02LogY ^ 2) 1 q11EdgeS002G023082P02LogP1 q11EdgeS002G023082P02LogP2 q11EdgeS002G023082P02LogP1_exact hBridge19
theorem q11EdgeS002G023082P02LogP3_exact : (q11EdgeS002G023082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G023082P02LogP3 := by
  have hBridge1 : q11EdgeS002G023082P02LogP3 = N3.frac (1611454730255836492575379010292029293738159762130055691890715986241) (83523353529380927334799738111833922296357797814638106099942150981265328449) := rfl
  have hBridge2 : q11EdgeS002G023082P02LogP2 = N3.frac (137450209589682416790132548164109679444773761) (19107562208224169319179593502022392780638571875201) := rfl
  have hBridge3 : q11EdgeS002G023082P02LogY = N3.frac (-108277034209) (2090746221343) := rfl
  have hInt4 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108277034209 : Int) * (-108277034209 : Int) * (4371219762060032748723649 : Int) = (11723916137096956255681 : Int) * 2090746221343 * 2090746221343 := rfl
  have hBridge8 : (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) = N3.frac (11723916137096956255681) (4371219762060032748723649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P02LogY ^ 2) = (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) := pow_two q11EdgeS002G023082P02LogY
  have hBridge10 : (q11EdgeS002G023082P02LogY ^ 2) = N3.frac (11723916137096956255681) (4371219762060032748723649) := hBridge9.trans hBridge8
  have hInt11 : (19107562208224169319179593502022392780638571875201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83523353529380927334799738111833922296357797814638106099942150981265328449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137450209589682416790132548164109679444773761 : Int) * (11723916137096956255681 : Int) * (83523353529380927334799738111833922296357797814638106099942150981265328449 : Int) = (1611454730255836492575379010292029293738159762130055691890715986241 : Int) * 19107562208224169319179593502022392780638571875201 * 4371219762060032748723649 := rfl
  have hBridge15 : (q11EdgeS002G023082P02LogP2 * (q11EdgeS002G023082P02LogY ^ 2)) = N3.frac (1611454730255836492575379010292029293738159762130055691890715986241) (83523353529380927334799738111833922296357797814638106099942150981265328449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83523353529380927334799738111833922296357797814638106099942150981265328449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83523353529380927334799738111833922296357797814638106099942150981265328449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1611454730255836492575379010292029293738159762130055691890715986241 : Int) * 83523353529380927334799738111833922296357797814638106099942150981265328449 = (1611454730255836492575379010292029293738159762130055691890715986241 : Int) * 83523353529380927334799738111833922296357797814638106099942150981265328449 := rfl
  have hBridge19 : (q11EdgeS002G023082P02LogP2 * (q11EdgeS002G023082P02LogY ^ 2)) = q11EdgeS002G023082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P02LogY ^ 2) 2 q11EdgeS002G023082P02LogP2 q11EdgeS002G023082P02LogP3 q11EdgeS002G023082P02LogP2_exact hBridge19
theorem q11EdgeS002G023082P02LogP4_exact : (q11EdgeS002G023082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G023082P02LogP4 := by
  have hBridge1 : q11EdgeS002G023082P02LogP4 = N3.frac (18892560116247624210583008437170480024820879010600660289029773012412455488489136474085121) (365098933541156493686748432611752330197245843790105837292198021591554836287242900937357721518790401) := rfl
  have hBridge2 : q11EdgeS002G023082P02LogP3 = N3.frac (1611454730255836492575379010292029293738159762130055691890715986241) (83523353529380927334799738111833922296357797814638106099942150981265328449) := rfl
  have hBridge3 : q11EdgeS002G023082P02LogY = N3.frac (-108277034209) (2090746221343) := rfl
  have hInt4 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108277034209 : Int) * (-108277034209 : Int) * (4371219762060032748723649 : Int) = (11723916137096956255681 : Int) * 2090746221343 * 2090746221343 := rfl
  have hBridge8 : (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) = N3.frac (11723916137096956255681) (4371219762060032748723649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P02LogY ^ 2) = (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) := pow_two q11EdgeS002G023082P02LogY
  have hBridge10 : (q11EdgeS002G023082P02LogY ^ 2) = N3.frac (11723916137096956255681) (4371219762060032748723649) := hBridge9.trans hBridge8
  have hInt11 : (83523353529380927334799738111833922296357797814638106099942150981265328449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (365098933541156493686748432611752330197245843790105837292198021591554836287242900937357721518790401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1611454730255836492575379010292029293738159762130055691890715986241 : Int) * (11723916137096956255681 : Int) * (365098933541156493686748432611752330197245843790105837292198021591554836287242900937357721518790401 : Int) = (18892560116247624210583008437170480024820879010600660289029773012412455488489136474085121 : Int) * 83523353529380927334799738111833922296357797814638106099942150981265328449 * 4371219762060032748723649 := rfl
  have hBridge15 : (q11EdgeS002G023082P02LogP3 * (q11EdgeS002G023082P02LogY ^ 2)) = N3.frac (18892560116247624210583008437170480024820879010600660289029773012412455488489136474085121) (365098933541156493686748432611752330197245843790105837292198021591554836287242900937357721518790401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (365098933541156493686748432611752330197245843790105837292198021591554836287242900937357721518790401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (365098933541156493686748432611752330197245843790105837292198021591554836287242900937357721518790401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18892560116247624210583008437170480024820879010600660289029773012412455488489136474085121 : Int) * 365098933541156493686748432611752330197245843790105837292198021591554836287242900937357721518790401 = (18892560116247624210583008437170480024820879010600660289029773012412455488489136474085121 : Int) * 365098933541156493686748432611752330197245843790105837292198021591554836287242900937357721518790401 := rfl
  have hBridge19 : (q11EdgeS002G023082P02LogP3 * (q11EdgeS002G023082P02LogY ^ 2)) = q11EdgeS002G023082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P02LogY ^ 2) 3 q11EdgeS002G023082P02LogP3 q11EdgeS002G023082P02LogP4 q11EdgeS002G023082P02LogP3_exact hBridge19
theorem q11EdgeS002G023082P02LogP5_exact : (q11EdgeS002G023082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G023082P02LogP5 := by
  have hBridge1 : q11EdgeS002G023082P02LogP5 = N3.frac (221494790417949869259465586529820233335142145252377711596990203822040082232904860478692816871869876822233822401) (1595927673402145798074691459727201574302048516335881628072418106634665017932437053613306770777417653089314261227403102893249) := rfl
  have hBridge2 : q11EdgeS002G023082P02LogP4 = N3.frac (18892560116247624210583008437170480024820879010600660289029773012412455488489136474085121) (365098933541156493686748432611752330197245843790105837292198021591554836287242900937357721518790401) := rfl
  have hBridge3 : q11EdgeS002G023082P02LogY = N3.frac (-108277034209) (2090746221343) := rfl
  have hInt4 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108277034209 : Int) * (-108277034209 : Int) * (4371219762060032748723649 : Int) = (11723916137096956255681 : Int) * 2090746221343 * 2090746221343 := rfl
  have hBridge8 : (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) = N3.frac (11723916137096956255681) (4371219762060032748723649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P02LogY ^ 2) = (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) := pow_two q11EdgeS002G023082P02LogY
  have hBridge10 : (q11EdgeS002G023082P02LogY ^ 2) = N3.frac (11723916137096956255681) (4371219762060032748723649) := hBridge9.trans hBridge8
  have hInt11 : (365098933541156493686748432611752330197245843790105837292198021591554836287242900937357721518790401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1595927673402145798074691459727201574302048516335881628072418106634665017932437053613306770777417653089314261227403102893249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18892560116247624210583008437170480024820879010600660289029773012412455488489136474085121 : Int) * (11723916137096956255681 : Int) * (1595927673402145798074691459727201574302048516335881628072418106634665017932437053613306770777417653089314261227403102893249 : Int) = (221494790417949869259465586529820233335142145252377711596990203822040082232904860478692816871869876822233822401 : Int) * 365098933541156493686748432611752330197245843790105837292198021591554836287242900937357721518790401 * 4371219762060032748723649 := rfl
  have hBridge15 : (q11EdgeS002G023082P02LogP4 * (q11EdgeS002G023082P02LogY ^ 2)) = N3.frac (221494790417949869259465586529820233335142145252377711596990203822040082232904860478692816871869876822233822401) (1595927673402145798074691459727201574302048516335881628072418106634665017932437053613306770777417653089314261227403102893249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1595927673402145798074691459727201574302048516335881628072418106634665017932437053613306770777417653089314261227403102893249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1595927673402145798074691459727201574302048516335881628072418106634665017932437053613306770777417653089314261227403102893249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (221494790417949869259465586529820233335142145252377711596990203822040082232904860478692816871869876822233822401 : Int) * 1595927673402145798074691459727201574302048516335881628072418106634665017932437053613306770777417653089314261227403102893249 = (221494790417949869259465586529820233335142145252377711596990203822040082232904860478692816871869876822233822401 : Int) * 1595927673402145798074691459727201574302048516335881628072418106634665017932437053613306770777417653089314261227403102893249 := rfl
  have hBridge19 : (q11EdgeS002G023082P02LogP4 * (q11EdgeS002G023082P02LogY ^ 2)) = q11EdgeS002G023082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P02LogY ^ 2) 4 q11EdgeS002G023082P02LogP4 q11EdgeS002G023082P02LogP5 q11EdgeS002G023082P02LogP4_exact hBridge19
theorem q11EdgeS002G023082P02LogP6_exact : (q11EdgeS002G023082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G023082P02LogP6 := by
  have hBridge1 : q11EdgeS002G023082P02LogP6 = N3.frac (2596786347663910752199861086288890532843984205987358111808653864898918257382982307787884049434020883045676517228014463207277301310081) (6976150584793949410747821647097036892757133472685593448829956966781916646855566493109562242817872424738661159130624551084589442180095516123848745601) := rfl
  have hBridge2 : q11EdgeS002G023082P02LogP5 = N3.frac (221494790417949869259465586529820233335142145252377711596990203822040082232904860478692816871869876822233822401) (1595927673402145798074691459727201574302048516335881628072418106634665017932437053613306770777417653089314261227403102893249) := rfl
  have hBridge3 : q11EdgeS002G023082P02LogY = N3.frac (-108277034209) (2090746221343) := rfl
  have hInt4 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108277034209 : Int) * (-108277034209 : Int) * (4371219762060032748723649 : Int) = (11723916137096956255681 : Int) * 2090746221343 * 2090746221343 := rfl
  have hBridge8 : (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) = N3.frac (11723916137096956255681) (4371219762060032748723649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P02LogY ^ 2) = (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) := pow_two q11EdgeS002G023082P02LogY
  have hBridge10 : (q11EdgeS002G023082P02LogY ^ 2) = N3.frac (11723916137096956255681) (4371219762060032748723649) := hBridge9.trans hBridge8
  have hInt11 : (1595927673402145798074691459727201574302048516335881628072418106634665017932437053613306770777417653089314261227403102893249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6976150584793949410747821647097036892757133472685593448829956966781916646855566493109562242817872424738661159130624551084589442180095516123848745601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (221494790417949869259465586529820233335142145252377711596990203822040082232904860478692816871869876822233822401 : Int) * (11723916137096956255681 : Int) * (6976150584793949410747821647097036892757133472685593448829956966781916646855566493109562242817872424738661159130624551084589442180095516123848745601 : Int) = (2596786347663910752199861086288890532843984205987358111808653864898918257382982307787884049434020883045676517228014463207277301310081 : Int) * 1595927673402145798074691459727201574302048516335881628072418106634665017932437053613306770777417653089314261227403102893249 * 4371219762060032748723649 := rfl
  have hBridge15 : (q11EdgeS002G023082P02LogP5 * (q11EdgeS002G023082P02LogY ^ 2)) = N3.frac (2596786347663910752199861086288890532843984205987358111808653864898918257382982307787884049434020883045676517228014463207277301310081) (6976150584793949410747821647097036892757133472685593448829956966781916646855566493109562242817872424738661159130624551084589442180095516123848745601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6976150584793949410747821647097036892757133472685593448829956966781916646855566493109562242817872424738661159130624551084589442180095516123848745601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6976150584793949410747821647097036892757133472685593448829956966781916646855566493109562242817872424738661159130624551084589442180095516123848745601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2596786347663910752199861086288890532843984205987358111808653864898918257382982307787884049434020883045676517228014463207277301310081 : Int) * 6976150584793949410747821647097036892757133472685593448829956966781916646855566493109562242817872424738661159130624551084589442180095516123848745601 = (2596786347663910752199861086288890532843984205987358111808653864898918257382982307787884049434020883045676517228014463207277301310081 : Int) * 6976150584793949410747821647097036892757133472685593448829956966781916646855566493109562242817872424738661159130624551084589442180095516123848745601 := rfl
  have hBridge19 : (q11EdgeS002G023082P02LogP5 * (q11EdgeS002G023082P02LogY ^ 2)) = q11EdgeS002G023082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P02LogY ^ 2) 5 q11EdgeS002G023082P02LogP5 q11EdgeS002G023082P02LogP6 q11EdgeS002G023082P02LogP5_exact hBridge19
def q11EdgeS002G023082P02LogPositive : QI := ⟨((705130114319 : Rat) / 549755813888), ((44070632145 : Rat) / 34359738368)⟩
theorem q11EdgeS002G023082P02LogPositive_exact : logPos q11EdgeS002G023082P02LogArgument q11EdgeS002G023082P02LogK = q11EdgeS002G023082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G023082P02LogArgument q11EdgeS002G023082P02LogK q11EdgeS002G023082P02LogDown q11EdgeS002G023082P02LogUp q11EdgeS002G023082P02LogY q11EdgeS002G023082P02LogH0 q11EdgeS002G023082P02LogP6 q11EdgeS002G023082P02LogPositive
    q11EdgeS002G023082P02LogDown_exact q11EdgeS002G023082P02LogUp_exact q11EdgeS002G023082P02LogY_exact q11EdgeS002G023082P02LogH0_exact q11EdgeS002G023082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P02LogDown = N3.frac (991234593567) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G023082P02LogUp = N3.frac (30976081049) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G023082P02LogY = N3.frac (-108277034209) (2090746221343) := rfl
  have hBridge7 : q11EdgeS002G023082P02LogH0 = N3.frac (5534841209078187112582248960638943985392418852052316380199718348405700069728944137144785691863364232646544040544718222525930092) (5529889388338435190328805907954753454956598109103829841270928739489114287135894390770107960743752167954473915152951751525107785) := rfl
  have hBridge8 : q11EdgeS002G023082P02LogP6 = N3.frac (2596786347663910752199861086288890532843984205987358111808653864898918257382982307787884049434020883045676517228014463207277301310081) (6976150584793949410747821647097036892757133472685593448829956966781916646855566493109562242817872424738661159130624551084589442180095516123848745601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (991234593567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 991234593566 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G023082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2090746221343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2090746221342 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-108277034209 : Int) * 1 < (0 : Int) * 2090746221343 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108277034208 rfl
  have hBridge16 : q11EdgeS002G023082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G023082P02LogY) = N3.frac (108277034209) (2090746221343) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-108277034209) (2090746221343))
  have hInt18 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5529889388338435190328805907954753454956598109103829841270928739489114287135894390770107960743752167954473915152951751525107785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11561595343113336903433449969781655051365681650674691088686837734803087724111246311445312274721163225046480631757493064393912538879542455255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-108277034209 : Int) * (5534841209078187112582248960638943985392418852052316380199718348405700069728944137144785691863364232646544040544718222525930092 : Int) * (11561595343113336903433449969781655051365681650674691088686837734803087724111246311445312274721163225046480631757493064393912538879542455255 : Int) = (-599296190936741787344771105037257632403969732332925170556575953862488967060634569695075947943863221972096883683685537974705806961026517228 : Int) * 2090746221343 * 5529889388338435190328805907954753454956598109103829841270928739489114287135894390770107960743752167954473915152951751525107785 := rfl
  have hBridge22 : (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogH0) = N3.frac (-599296190936741787344771105037257632403969732332925170556575953862488967060634569695075947943863221972096883683685537974705806961026517228) (11561595343113336903433449969781655051365681650674691088686837734803087724111246311445312274721163225046480631757493064393912538879542455255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11561595343113336903433449969781655051365681650674691088686837734803087724111246311445312274721163225046480631757493064393912538879542455255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11561595343113336903433449969781655051365681650674691088686837734803087724111246311445312274721163225046480631757493064393912538879542455255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-599296190936741787344771105037257632403969732332925170556575953862488967060634569695075947943863221972096883683685537974705806961026517228 : Int) * (11561595343113336903433449969781655051365681650674691088686837734803087724111246311445312274721163225046480631757493064393912538879542455255 : Int) = (-1198592381873483574689542210074515264807939464665850341113151907724977934121269139390151895887726443944193767367371075949411613922053034456 : Int) * 1 * 11561595343113336903433449969781655051365681650674691088686837734803087724111246311445312274721163225046480631757493064393912538879542455255 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogH0)) = N3.frac (-1198592381873483574689542210074515264807939464665850341113151907724977934121269139390151895887726443944193767367371075949411613922053034456) (11561595343113336903433449969781655051365681650674691088686837734803087724111246311445312274721163225046480631757493064393912538879542455255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6976150584793949410747821647097036892757133472685593448829956966781916646855566493109562242817872424738661159130624551084589442180095516123848745601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14585360474677709444770509540536628328783842733025708005414747952840590000156464588154499105272331012568992972737193703131731048596546880422754094871361243562143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108277034209 : Int) * (2596786347663910752199861086288890532843984205987358111808653864898918257382982307787884049434020883045676517228014463207277301310081 : Int) * (14585360474677709444770509540536628328783842733025708005414747952840590000156464588154499105272331012568992972737193703131731048596546880422754094871361243562143 : Int) = (281172324199469431750667280845150101081404315931548876893839261391900236481751842154790488336292926241957104365445699885841136211700840953560929 : Int) * 2090746221343 * 6976150584793949410747821647097036892757133472685593448829956966781916646855566493109562242817872424738661159130624551084589442180095516123848745601 := rfl
  have hBridge32 : ((-q11EdgeS002G023082P02LogY) * q11EdgeS002G023082P02LogP6) = N3.frac (281172324199469431750667280845150101081404315931548876893839261391900236481751842154790488336292926241957104365445699885841136211700840953560929) (14585360474677709444770509540536628328783842733025708005414747952840590000156464588154499105272331012568992972737193703131731048596546880422754094871361243562143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2090746221343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-108277034209 : Int) * (-108277034209 : Int) * (4371219762060032748723649 : Int) = (11723916137096956255681 : Int) * 2090746221343 * 2090746221343 := rfl
  have hBridge37 : (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) = N3.frac (11723916137096956255681) (4371219762060032748723649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G023082P02LogY ^ 2) = (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogY) := pow_two q11EdgeS002G023082P02LogY
  have hBridge39 : (q11EdgeS002G023082P02LogY ^ 2) = N3.frac (11723916137096956255681) (4371219762060032748723649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4371219762060032748723649 - (11723916137096956255681 : Int) * 1) * (4371219762060032748723649 : Int) = (4359495845922935792467968 : Int) * 1 * 4371219762060032748723649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G023082P02LogY ^ 2)) = N3.frac (4359495845922935792467968) (4371219762060032748723649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14585360474677709444770509540536628328783842733025708005414747952840590000156464588154499105272331012568992972737193703131731048596546880422754094871361243562143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4371219762060032748723649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14546241521080678717112140654412046598796739774623614682467995462066013128591648030677009169700478867529140115690051143614399081714851218641582305052750277246976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4359495845922935792467968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (281172324199469431750667280845150101081404315931548876893839261391900236481751842154790488336292926241957104365445699885841136211700840953560929 : Int) * 4371219762060032748723649 * (14546241521080678717112140654412046598796739774623614682467995462066013128591648030677009169700478867529140115690051143614399081714851218641582305052750277246976 : Int) = (281172324199469431750667280845150101081404315931548876893839261391900236481751842154790488336292926241957104365445699885841136211700840953560929 : Int) * 14585360474677709444770509540536628328783842733025708005414747952840590000156464588154499105272331012568992972737193703131731048596546880422754094871361243562143 * (4359495845922935792467968 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G023082P02LogY) * q11EdgeS002G023082P02LogP6) / ((1 : Rat) - (q11EdgeS002G023082P02LogY ^ 2))) = N3.frac (281172324199469431750667280845150101081404315931548876893839261391900236481751842154790488336292926241957104365445699885841136211700840953560929) (14546241521080678717112140654412046598796739774623614682467995462066013128591648030677009169700478867529140115690051143614399081714851218641582305052750277246976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14546241521080678717112140654412046598796739774623614682467995462066013128591648030677009169700478867529140115690051143614399081714851218641582305052750277246976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7273120760540339358556070327206023299398369887311807341233997731033006564295824015338504584850239433764570057845025571807199540857425609320791152526375138623488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (281172324199469431750667280845150101081404315931548876893839261391900236481751842154790488336292926241957104365445699885841136211700840953560929 : Int) * (7273120760540339358556070327206023299398369887311807341233997731033006564295824015338504584850239433764570057845025571807199540857425609320791152526375138623488 : Int) = (281172324199469431750667280845150101081404315931548876893839261391900236481751842154790488336292926241957104365445699885841136211700840953560929 : Int) * 1 * 14546241521080678717112140654412046598796739774623614682467995462066013128591648030677009169700478867529140115690051143614399081714851218641582305052750277246976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G023082P02LogY) * q11EdgeS002G023082P02LogP6) / ((1 : Rat) - (q11EdgeS002G023082P02LogY ^ 2)))) = N3.frac (281172324199469431750667280845150101081404315931548876893839261391900236481751842154790488336292926241957104365445699885841136211700840953560929) (7273120760540339358556070327206023299398369887311807341233997731033006564295824015338504584850239433764570057845025571807199540857425609320791152526375138623488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G023082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G023082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G023082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G023082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((30976081049 : Int) * 1099511627776 - (991234593567 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G023082P02LogUp - q11EdgeS002G023082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (991234593567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (991234593567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (991234593567 : Int) = (1 : Int) * 1099511627776 * (991234593567 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G023082P02LogUp - q11EdgeS002G023082P02LogDown) / q11EdgeS002G023082P02LogDown) = N3.frac (1) (991234593567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11561595343113336903433449969781655051365681650674691088686837734803087724111246311445312274721163225046480631757493064393912538879542455255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7273120760540339358556070327206023299398369887311807341233997731033006564295824015338504584850239433764570057845025571807199540857425609320791152526375138623488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2800151492808030653044087075974318970268372406615045826375089126447707527253892245905324265167342181999359472270334845145771823230108859588504593722654428370042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1198592381873483574689542210074515264807939464665850341113151907724977934121269139390151895887726443944193767367371075949411613922053034456 : Int) * 7273120760540339358556070327206023299398369887311807341233997731033006564295824015338504584850239433764570057845025571807199540857425609320791152526375138623488 - (281172324199469431750667280845150101081404315931548876893839261391900236481751842154790488336292926241957104365445699885841136211700840953560929 : Int) * 11561595343113336903433449969781655051365681650674691088686837734803087724111246311445312274721163225046480631757493064393912538879542455255) * (2800151492808030653044087075974318970268372406615045826375089126447707527253892245905324265167342181999359472270334845145771823230108859588504593722654428370042880 : Int) = (-290292139429573928770527001036710145816467327223236414819866790974670402823718938051761759648041803623499625681038627663539858971848379664371682231797487319863521 : Int) * 11561595343113336903433449969781655051365681650674691088686837734803087724111246311445312274721163225046480631757493064393912538879542455255 * 7273120760540339358556070327206023299398369887311807341233997731033006564295824015338504584850239433764570057845025571807199540857425609320791152526375138623488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P02LogY) * q11EdgeS002G023082P02LogP6) / ((1 : Rat) - (q11EdgeS002G023082P02LogY ^ 2))))) = N3.frac (-290292139429573928770527001036710145816467327223236414819866790974670402823718938051761759648041803623499625681038627663539858971848379664371682231797487319863521) (2800151492808030653044087075974318970268372406615045826375089126447707527253892245905324265167342181999359472270334845145771823230108859588504593722654428370042880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G023082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2800151492808030653044087075974318970268372406615045826375089126447707527253892245905324265167342181999359472270334845145771823230108859588504593722654428370042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (267043256073763909630211551282340905215108147298340399396428024906893494344128822889835764424070566368041941859277233614518339465151678046083888408914034688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-290292139429573928770527001036710145816467327223236414819866790974670402823718938051761759648041803623499625681038627663539858971848379664371682231797487319863521 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2800151492808030653044087075974318970268372406615045826375089126447707527253892245905324265167342181999359472270334845145771823230108859588504593722654428370042880) * (267043256073763909630211551282340905215108147298340399396428024906893494344128822889835764424070566368041941859277233614518339465151678046083888408914034688000000000000000000000 : Int) = (342516144307293216358312806333328587427620570330846932118182378314169011874897559102203719237008744560813625441188573671909518250433014166348574106766335965658773045979942973167 : Int) * 2800151492808030653044087075974318970268372406615045826375089126447707527253892245905324265167342181999359472270334845145771823230108859588504593722654428370042880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P02LogY) * q11EdgeS002G023082P02LogP6) / ((1 : Rat) - (q11EdgeS002G023082P02LogY ^ 2))))) + ((q11EdgeS002G023082P02LogK : Rat) * L2.lo)) = N3.frac (342516144307293216358312806333328587427620570330846932118182378314169011874897559102203719237008744560813625441188573671909518250433014166348574106766335965658773045979942973167) (267043256073763909630211551282340905215108147298340399396428024906893494344128822889835764424070566368041941859277233614518339465151678046083888408914034688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11561595343113336903433449969781655051365681650674691088686837734803087724111246311445312274721163225046480631757493064393912538879542455255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7273120760540339358556070327206023299398369887311807341233997731033006564295824015338504584850239433764570057845025571807199540857425609320791152526375138623488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (311127943645336739227120786219368774474263600735005091819454347383078614139321360656147140574149131333262163585592760571752424803345428843167177080294936485560320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1198592381873483574689542210074515264807939464665850341113151907724977934121269139390151895887726443944193767367371075949411613922053034456 : Int) * 7273120760540339358556070327206023299398369887311807341233997731033006564295824015338504584850239433764570057845025571807199540857425609320791152526375138623488 + (281172324199469431750667280845150101081404315931548876893839261391900236481751842154790488336292926241957104365445699885841136211700840953560929 : Int) * 11561595343113336903433449969781655051365681650674691088686837734803087724111246311445312274721163225046480631757493064393912538879542455255) * (311127943645336739227120786219368774474263600735005091819454347383078614139321360656147140574149131333262163585592760571752424803345428843167177080294936485560320 : Int) = (-32254682158841523585315263049471966422517897384184286904282613742448354951943074032064407633235927159424845192831713484063277508739940840744088802461105897549799 : Int) * 11561595343113336903433449969781655051365681650674691088686837734803087724111246311445312274721163225046480631757493064393912538879542455255 * 7273120760540339358556070327206023299398369887311807341233997731033006564295824015338504584850239433764570057845025571807199540857425609320791152526375138623488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P02LogY) * q11EdgeS002G023082P02LogP6) / ((1 : Rat) - (q11EdgeS002G023082P02LogY ^ 2))))) = N3.frac (-32254682158841523585315263049471966422517897384184286904282613742448354951943074032064407633235927159424845192831713484063277508739940840744088802461105897549799) (311127943645336739227120786219368774474263600735005091819454347383078614139321360656147140574149131333262163585592760571752424803345428843167177080294936485560320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (311127943645336739227120786219368774474263600735005091819454347383078614139321360656147140574149131333262163585592760571752424803345428843167177080294936485560320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (991234593567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2800151492808030653044087075974318970268372406615045826375089126447707527253892245905324265167342181999359472270334845145771823230108859588504593722654428370042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32254682158841523585315263049471966422517897384184286904282613742448354951943074032064407633235927159424845192831713484063277508739940840744088802461105897549799 : Int) * 991234593567 + (1 : Int) * 311127943645336739227120786219368774474263600735005091819454347383078614139321360656147140574149131333262163585592760571752424803345428843167177080294936485560320) * (2800151492808030653044087075974318970268372406615045826375089126447707527253892245905324265167342181999359472270334845145771823230108859588504593722654428370042880 : Int) = (-290292139426748799264416486047392319158313946333918490244419713858131188670576705490720006558055497510738429074577188971528666903344627308365949752780280923467551 : Int) * 311127943645336739227120786219368774474263600735005091819454347383078614139321360656147140574149131333262163585592760571752424803345428843167177080294936485560320 * 991234593567 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P02LogY) * q11EdgeS002G023082P02LogP6) / ((1 : Rat) - (q11EdgeS002G023082P02LogY ^ 2))))) + ((q11EdgeS002G023082P02LogUp - q11EdgeS002G023082P02LogDown) / q11EdgeS002G023082P02LogDown)) = N3.frac (-290292139426748799264416486047392319158313946333918490244419713858131188670576705490720006558055497510738429074577188971528666903344627308365949752780280923467551) (2800151492808030653044087075974318970268372406615045826375089126447707527253892245905324265167342181999359472270334845145771823230108859588504593722654428370042880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G023082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2800151492808030653044087075974318970268372406615045826375089126447707527253892245905324265167342181999359472270334845145771823230108859588504593722654428370042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (267043256073763909630211551282340905215108147298340399396428024906893494344128822889835764424070566368041941859277233614518339465151678046083888408914034688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-290292139426748799264416486047392319158313946333918490244419713858131188670576705490720006558055497510738429074577188971528666903344627308365949752780280923467551 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2800151492808030653044087075974318970268372406615045826375089126447707527253892245905324265167342181999359472270334845145771823230108859588504593722654428370042880) * (267043256073763909630211551282340905215108147298340399396428024906893494344128822889835764424070566368041941859277233614518339465151678046083888408914034688000000000000000000000 : Int) = (342516144307562641703896800051946397482804129275669869369844043460974708916017364515825351636042681119019405960368501789281068907042017428515291266559944069942389988142009323793 : Int) * 2800151492808030653044087075974318970268372406615045826375089126447707527253892245905324265167342181999359472270334845145771823230108859588504593722654428370042880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P02LogY) * q11EdgeS002G023082P02LogP6) / ((1 : Rat) - (q11EdgeS002G023082P02LogY ^ 2))))) + ((q11EdgeS002G023082P02LogUp - q11EdgeS002G023082P02LogDown) / q11EdgeS002G023082P02LogDown)) + ((q11EdgeS002G023082P02LogK : Rat) * L2.hi)) = N3.frac (342516144307562641703896800051946397482804129275669869369844043460974708916017364515825351636042681119019405960368501789281068907042017428515291266559944069942389988142009323793) (267043256073763909630211551282340905215108147298340399396428024906893494344128822889835764424070566368041941859277233614518339465151678046083888408914034688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (267043256073763909630211551282340905215108147298340399396428024906893494344128822889835764424070566368041941859277233614518339465151678046083888408914034688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1410260228638 : Int) * 267043256073763909630211551282340905215108147298340399396428024906893494344128822889835764424070566368041941859277233614518339465151678046083888408914034688000000000000000000000 ≤ (342516144307293216358312806333328587427620570330846932118182378314169011874897559102203719237008744560813625441188573671909518250433014166348574106766335965658773045979942973167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49006878316152216802010122299519486116887547199658780944634975280215260167583464085506156365393348963400495534159207352678908272358790264034676894827393016360791474501259886592 rfl
  have hInt115 : (342516144307293216358312806333328587427620570330846932118182378314169011874897559102203719237008744560813625441188573671909518250433014166348574106766335965658773045979942973167 : Int) * 1099511627776 < ((1410260228638 : Int)+1) * 267043256073763909630211551282340905215108147298340399396428024906893494344128822889835764424070566368041941859277233614518339465151678046083888408914034688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218036377757611692828201428982821419098220600098681618451793049626678234176545358804329608058677217404641446325118026261839431192792887782049211514086641671639208525498740113407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P02LogY) * q11EdgeS002G023082P02LogP6) / ((1 : Rat) - (q11EdgeS002G023082P02LogY ^ 2))))) + ((q11EdgeS002G023082P02LogK : Rat) * L2.lo))) = N3.frac (1410260228638) 1099511627776 := root129_rdn_cert (1410260228638 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (267043256073763909630211551282340905215108147298340399396428024906893494344128822889835764424070566368041941859277233614518339465151678046083888408914034688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1410260228640 : Int)-1) * 267043256073763909630211551282340905215108147298340399396428024906893494344128822889835764424070566368041941859277233614518339465151678046083888408914034688000000000000000000000 < (342516144307562641703896800051946397482804129275669869369844043460974708916017364515825351636042681119019405960368501789281068907042017428515291266559944069942389988142009323793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78199922529556574060226221616433862796892105577343587931184910845265821986952643623773946919275491211471706632746818779567357969028373272812335427018580773826009451010476474367 rfl
  have hInt119 : (342516144307562641703896800051946397482804129275669869369844043460974708916017364515825351636042681119019405960368501789281068907042017428515291266559944069942389988142009323793 : Int) * 1099511627776 ≤ (1410260228640 : Int) * 267043256073763909630211551282340905215108147298340399396428024906893494344128822889835764424070566368041941859277233614518339465151678046083888408914034688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188843333544207335569985329665907042418216041720996811465243114061627672357176179266061817504795075156570235226530414834950981496123304773271552981895453914173990548989523525632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P02LogY) * q11EdgeS002G023082P02LogP6) / ((1 : Rat) - (q11EdgeS002G023082P02LogY ^ 2))))) + ((q11EdgeS002G023082P02LogUp - q11EdgeS002G023082P02LogDown) / q11EdgeS002G023082P02LogDown)) + ((q11EdgeS002G023082P02LogK : Rat) * L2.hi))) = N3.frac (1410260228640) 1099511627776 := root129_rup_cert (1410260228640 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G023082P02LogPositive.lo = N3.frac (705130114319) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G023082P02LogPositive.hi = N3.frac (44070632145) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1410260228638 : Int) * 549755813888 = (705130114319 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P02LogY) * q11EdgeS002G023082P02LogP6) / ((1 : Rat) - (q11EdgeS002G023082P02LogY ^ 2))))) + ((q11EdgeS002G023082P02LogK : Rat) * L2.lo))) = q11EdgeS002G023082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1410260228640 : Int) * 34359738368 = (44070632145 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G023082P02LogY * q11EdgeS002G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P02LogY) * q11EdgeS002G023082P02LogP6) / ((1 : Rat) - (q11EdgeS002G023082P02LogY ^ 2))))) + ((q11EdgeS002G023082P02LogUp - q11EdgeS002G023082P02LogDown) / q11EdgeS002G023082P02LogDown)) + ((q11EdgeS002G023082P02LogK : Rat) * L2.hi))) = q11EdgeS002G023082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G023082P02LogValue : QI := ⟨((705130114319 : Rat) / 549755813888), ((44070632145 : Rat) / 34359738368)⟩
theorem q11EdgeS002G023082P02LogValue_exact : logI q11EdgeS002G023082P02LogArgument = q11EdgeS002G023082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G023082P02LogArgument q11EdgeS002G023082P02LogK q11EdgeS002G023082P02LogPositive q11EdgeS002G023082P02LogValue q11EdgeS002G023082P02LogK_exact q11EdgeS002G023082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P02LogArgument = N3.frac (91296894486702635269299533954804144033092681) (25317416714321952595474113293215092025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25317416714321952595474113293215092025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25317416714321952595474113293215092024999999 rfl
  have hInt7 : (0 : Int) * 25317416714321952595474113293215092025000000 < (91296894486702635269299533954804144033092681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91296894486702635269299533954804144033092680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G023082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082P02LogPositive.lo = N3.frac (705130114319) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G023082P02LogPositive.hi = N3.frac (44070632145) (34359738368) := rfl
  have hBridge11 : q11EdgeS002G023082P02LogValue.lo = N3.frac (705130114319) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G023082P02LogValue.hi = N3.frac (44070632145) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (705130114319 : Int) * 549755813888 = (705130114319 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G023082P02LogPositive.lo = q11EdgeS002G023082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (44070632145 : Int) * 34359738368 = (44070632145 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS002G023082P02LogPositive.hi = q11EdgeS002G023082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G023082P02AtanMagnitude : Rat := ((9511426662469047255709 : Rat) / 910855274550000000000)
def q11EdgeS002G023082P02AtanReduced : Rat := ((910855274550000000000 : Rat) / 9511426662469047255709)
def q11EdgeS002G023082P02AtanRatio : Rat := ((910855274550000000000 : Rat) / 9511426662469047255709)
def q11EdgeS002G023082P02AtanDown : Rat := ((105293979665 : Rat) / 1099511627776)
def q11EdgeS002G023082P02AtanUp : Rat := ((52646989833 : Rat) / 549755813888)
def q11EdgeS002G023082P02AtanIndex : Nat := 0
theorem q11EdgeS002G023082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G023082P02AtanArgument = q11EdgeS002G023082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G023082P02AtanArgument = N3.frac (9511426662469047255709) (910855274550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt5 : (0 : Int) * 910855274550000000000 ≤ (9511426662469047255709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9511426662469047255709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G023082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G023082P02AtanMagnitude = N3.frac (9511426662469047255709) (910855274550000000000) := rfl
  have hInt8 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9511426662469047255709 : Int) * 910855274550000000000 = (9511426662469047255709 : Int) * 910855274550000000000 := rfl
  have hBridge11 : q11EdgeS002G023082P02AtanArgument = q11EdgeS002G023082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G023082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G023082P02AtanMagnitude = q11EdgeS002G023082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G023082P02AtanMagnitude = N3.frac (9511426662469047255709) (910855274550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt5 : (1 : Int) * 910855274550000000000 < (9511426662469047255709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8600571387919047255708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G023082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9511426662469047255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9511426662469047255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 910855274550000000000 * (9511426662469047255709 : Int) = (910855274550000000000 : Int) * 1 * (9511426662469047255709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G023082P02AtanMagnitude) = N3.frac (910855274550000000000) (9511426662469047255709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G023082P02AtanReduced = N3.frac (910855274550000000000) (9511426662469047255709) := rfl
  have hInt14 : (9511426662469047255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9511426662469047255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (910855274550000000000 : Int) * 9511426662469047255709 = (910855274550000000000 : Int) * 9511426662469047255709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G023082P02AtanMagnitude) = q11EdgeS002G023082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G023082P02AtanIndex_exact : atIdx q11EdgeS002G023082P02AtanReduced = q11EdgeS002G023082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G023082P02AtanReduced = N3.frac (910855274550000000000) (9511426662469047255709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9511426662469047255709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9511426662469047255708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (910855274550000000000 : Int) * 8 < (1 : Int) * 9511426662469047255709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2224584466069047255708 rfl
  have hBridge13 : q11EdgeS002G023082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G023082P02AtanIndex]
theorem q11EdgeS002G023082P02AtanRatio_exact : (q11EdgeS002G023082P02AtanReduced - (q11EdgeS002G023082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G023082P02AtanReduced * ((q11EdgeS002G023082P02AtanIndex : Rat) / 4)) = q11EdgeS002G023082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G023082P02AtanReduced = N3.frac (910855274550000000000) (9511426662469047255709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G023082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G023082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G023082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G023082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9511426662469047255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9511426662469047255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((910855274550000000000 : Int) * 1 - (0 : Int) * 9511426662469047255709) * (9511426662469047255709 : Int) = (910855274550000000000 : Int) * 9511426662469047255709 * 1 := rfl
  have hBridge16 : (q11EdgeS002G023082P02AtanReduced - ((q11EdgeS002G023082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (910855274550000000000) (9511426662469047255709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9511426662469047255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (910855274550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9511426662469047255709 * 1 := rfl
  have hBridge22 : (q11EdgeS002G023082P02AtanReduced * ((q11EdgeS002G023082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G023082P02AtanReduced * ((q11EdgeS002G023082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9511426662469047255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9511426662469047255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (910855274550000000000 : Int) * 1 * (9511426662469047255709 : Int) = (910855274550000000000 : Int) * 9511426662469047255709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082P02AtanReduced - ((q11EdgeS002G023082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082P02AtanReduced * ((q11EdgeS002G023082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (910855274550000000000) (9511426662469047255709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G023082P02AtanRatio = N3.frac (910855274550000000000) (9511426662469047255709) := rfl
  have hInt35 : (9511426662469047255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9511426662469047255709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (910855274550000000000 : Int) * 9511426662469047255709 = (910855274550000000000 : Int) * 9511426662469047255709 := rfl
  have hBridge38 : ((q11EdgeS002G023082P02AtanReduced - ((q11EdgeS002G023082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082P02AtanReduced * ((q11EdgeS002G023082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G023082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G023082P02AtanDown_exact : rdn q11EdgeS002G023082P02AtanRatio = q11EdgeS002G023082P02AtanDown := by
  have hBridge1 : q11EdgeS002G023082P02AtanRatio = N3.frac (910855274550000000000) (9511426662469047255709) := rfl
  have hInt2 : 0 < (9511426662469047255709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (105293979665 : Int) * 9511426662469047255709 ≤ (910855274550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5671205466252498842515 rfl
  have hInt4 : (910855274550000000000 : Int) * 1099511627776 < ((105293979665 : Int)+1) * 9511426662469047255709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3840221196216548413193 rfl
  have hBridge5 : (rdn q11EdgeS002G023082P02AtanRatio) = N3.frac (105293979665) 1099511627776 := root129_rdn_cert (105293979665 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082P02AtanDown = N3.frac (105293979665) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105293979665 : Int) * 1099511627776 = (105293979665 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G023082P02AtanRatio) = q11EdgeS002G023082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G023082P02AtanUp_exact : rup q11EdgeS002G023082P02AtanRatio = q11EdgeS002G023082P02AtanUp := by
  have hBridge1 : q11EdgeS002G023082P02AtanRatio = N3.frac (910855274550000000000) (9511426662469047255709) := rfl
  have hInt2 : 0 < (9511426662469047255709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((105293979666 : Int)-1) * 9511426662469047255709 < (910855274550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5671205466252498842514 rfl
  have hInt4 : (910855274550000000000 : Int) * 1099511627776 ≤ (105293979666 : Int) * 9511426662469047255709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3840221196216548413194 rfl
  have hBridge5 : (rup q11EdgeS002G023082P02AtanRatio) = N3.frac (105293979666) 1099511627776 := root129_rup_cert (105293979666 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082P02AtanUp = N3.frac (52646989833) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105293979666 : Int) * 549755813888 = (52646989833 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G023082P02AtanRatio) = q11EdgeS002G023082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G023082P02AtanH0 : Rat := ((254865526882626638803025802616550475639002950943906321139722582479397365912877476687401181125930504587605637266052884243799 : Rat) / (99 * 2 ^ 400))
def q11EdgeS002G023082P02AtanH1 : Rat := ((70102238243119433182309782989439430045629415277440469019678807946517394483007432447293192080162953 : Rat) / (99 * 2 ^ 320))
def q11EdgeS002G023082P02AtanH2 : Rat := ((173780158520099668270745877775325397614230616019468619608181793137329523699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G023082P02AtanH3 : Rat := ((143664363698115038835154932111536675101770379020799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G023082P02AtanH4 : Rat := ((13198402616377680020157911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G023082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082P02AtanP1 : Rat := ((11086822153693433512225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G023082P02AtanP2 : Rat := ((122917625467627503459418302676726699224450625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G023082P02AtanP3 : Rat := ((1362765853113884790448337022371865537868777822314337605489846390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G023082P02AtanP4 : Rat := ((15108742650599949438497445284797053923014647487419481240561421483897562139851833062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G023082P02AtanP5 : Rat := ((167507942733124366656922566359938071653340936805176855188945852243375631345221044736066266707920250404775390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G023082P02AtanP6 : Rat := ((1857130770413214216211078254943612481315194125193477721655863432625272635415027728995316954333690892198587745233863392658340087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G023082P02AtanH6_exact : hsum (-q11EdgeS002G023082P02AtanDown ^ 2) 6 0 = q11EdgeS002G023082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G023082P02AtanDown = N3.frac (105293979665) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105293979665 : Int) * (105293979665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11086822153693433512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P02AtanDown ^ 2) = (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) := pow_two q11EdgeS002G023082P02AtanDown
  have hBridge8 : (q11EdgeS002G023082P02AtanDown ^ 2) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P02AtanDown ^ 2)) = N3.frac (-11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G023082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G023082P02AtanH5_exact : hsum (-q11EdgeS002G023082P02AtanDown ^ 2) 5 1 = q11EdgeS002G023082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G023082P02AtanDown = N3.frac (105293979665) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105293979665 : Int) * (105293979665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11086822153693433512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P02AtanDown ^ 2) = (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) := pow_two q11EdgeS002G023082P02AtanDown
  have hBridge8 : (q11EdgeS002G023082P02AtanDown ^ 2) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P02AtanDown ^ 2)) = N3.frac (-11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11086822153693433512225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P02AtanDown ^ 2)) * q11EdgeS002G023082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082P02AtanDown ^ 2)) * q11EdgeS002G023082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082P02AtanDown ^ 2)) * q11EdgeS002G023082P02AtanH6)) = q11EdgeS002G023082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P02AtanDown ^ 2) 5 0 q11EdgeS002G023082P02AtanH6 q11EdgeS002G023082P02AtanH5 q11EdgeS002G023082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4a14acb05b18ec33 : q11EdgeS002G023082P02AtanH4 = N3.frac (13198402616377680020157911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G023082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P02AtanH4_exact : hsum (-q11EdgeS002G023082P02AtanDown ^ 2) 4 2 = q11EdgeS002G023082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G023082P02AtanDown = N3.frac (105293979665) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105293979665 : Int) * (105293979665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11086822153693433512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P02AtanDown ^ 2) = (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) := pow_two q11EdgeS002G023082P02AtanDown
  have hBridge8 : (q11EdgeS002G023082P02AtanDown ^ 2) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P02AtanDown ^ 2)) = N3.frac (-11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P02AtanH4 = N3.frac (13198402616377680020157911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a14acb05b18ec33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11086822153693433512225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11086822153693433512225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P02AtanDown ^ 2)) * q11EdgeS002G023082P02AtanH5) = N3.frac (-11086822153693433512225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11086822153693433512225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13198402616377680020157911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082P02AtanDown ^ 2)) * q11EdgeS002G023082P02AtanH5)) = N3.frac (13198402616377680020157911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13198402616377680020157911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13198402616377680020157911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082P02AtanDown ^ 2)) * q11EdgeS002G023082P02AtanH5)) = q11EdgeS002G023082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P02AtanDown ^ 2) 4 1 q11EdgeS002G023082P02AtanH5 q11EdgeS002G023082P02AtanH4 q11EdgeS002G023082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9df06f47997a5584 : q11EdgeS002G023082P02AtanH3 = N3.frac (143664363698115038835154932111536675101770379020799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G023082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P02AtanH3_exact : hsum (-q11EdgeS002G023082P02AtanDown ^ 2) 3 3 = q11EdgeS002G023082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G023082P02AtanDown = N3.frac (105293979665) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105293979665 : Int) * (105293979665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11086822153693433512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P02AtanDown ^ 2) = (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) := pow_two q11EdgeS002G023082P02AtanDown
  have hBridge8 : (q11EdgeS002G023082P02AtanDown ^ 2) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P02AtanDown ^ 2)) = N3.frac (-11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P02AtanH3 = N3.frac (143664363698115038835154932111536675101770379020799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9df06f47997a5584
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P02AtanH4 = N3.frac (13198402616377680020157911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a14acb05b18ec33
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11086822153693433512225 : Int) * (13198402616377680020157911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-146328342520621438144266618196477692023848961975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P02AtanDown ^ 2)) * q11EdgeS002G023082P02AtanH4) = N3.frac (-146328342520621438144266618196477692023848961975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-146328342520621438144266618196477692023848961975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143664363698115038835154932111536675101770379020799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082P02AtanDown ^ 2)) * q11EdgeS002G023082P02AtanH4)) = N3.frac (143664363698115038835154932111536675101770379020799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143664363698115038835154932111536675101770379020799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143664363698115038835154932111536675101770379020799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082P02AtanDown ^ 2)) * q11EdgeS002G023082P02AtanH4)) = q11EdgeS002G023082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P02AtanDown ^ 2) 3 2 q11EdgeS002G023082P02AtanH4 q11EdgeS002G023082P02AtanH3 q11EdgeS002G023082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c65d48bcb6bff9b3 : q11EdgeS002G023082P02AtanH2 = N3.frac (173780158520099668270745877775325397614230616019468619608181793137329523699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G023082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P02AtanH2_exact : hsum (-q11EdgeS002G023082P02AtanDown ^ 2) 2 4 = q11EdgeS002G023082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G023082P02AtanDown = N3.frac (105293979665) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105293979665 : Int) * (105293979665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11086822153693433512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P02AtanDown ^ 2) = (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) := pow_two q11EdgeS002G023082P02AtanDown
  have hBridge8 : (q11EdgeS002G023082P02AtanDown ^ 2) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P02AtanDown ^ 2)) = N3.frac (-11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P02AtanH2 = N3.frac (173780158520099668270745877775325397614230616019468619608181793137329523699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c65d48bcb6bff9b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P02AtanH3 = N3.frac (143664363698115038835154932111536675101770379020799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9df06f47997a5584
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11086822153693433512225 : Int) * (143664363698115038835154932111536675101770379020799 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-227540178592076071600114959644707090538057954243531449171444158127966825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P02AtanDown ^ 2)) * q11EdgeS002G023082P02AtanH3) = N3.frac (-227540178592076071600114959644707090538057954243531449171444158127966825) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-227540178592076071600114959644707090538057954243531449171444158127966825 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173780158520099668270745877775325397614230616019468619608181793137329523699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082P02AtanDown ^ 2)) * q11EdgeS002G023082P02AtanH3)) = N3.frac (173780158520099668270745877775325397614230616019468619608181793137329523699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173780158520099668270745877775325397614230616019468619608181793137329523699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173780158520099668270745877775325397614230616019468619608181793137329523699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082P02AtanDown ^ 2)) * q11EdgeS002G023082P02AtanH3)) = q11EdgeS002G023082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P02AtanDown ^ 2) 2 3 q11EdgeS002G023082P02AtanH3 q11EdgeS002G023082P02AtanH2 q11EdgeS002G023082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b03092f27adbe7ff : q11EdgeS002G023082P02AtanH1 = N3.frac (70102238243119433182309782989439430045629415277440469019678807946517394483007432447293192080162953) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G023082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P02AtanH1_exact : hsum (-q11EdgeS002G023082P02AtanDown ^ 2) 1 5 = q11EdgeS002G023082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G023082P02AtanDown = N3.frac (105293979665) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105293979665 : Int) * (105293979665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11086822153693433512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P02AtanDown ^ 2) = (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) := pow_two q11EdgeS002G023082P02AtanDown
  have hBridge8 : (q11EdgeS002G023082P02AtanDown ^ 2) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P02AtanDown ^ 2)) = N3.frac (-11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P02AtanH1 = N3.frac (70102238243119433182309782989439430045629415277440469019678807946517394483007432447293192080162953) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b03092f27adbe7ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P02AtanH2 = N3.frac (173780158520099668270745877775325397614230616019468619608181793137329523699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c65d48bcb6bff9b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11086822153693433512225 : Int) * (173780158520099668270745877775325397614230616019468619608181793137329523699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-385333942270599536725933314155789736259833960329072388573565111615856467753705703464556788744055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P02AtanDown ^ 2)) * q11EdgeS002G023082P02AtanH2) = N3.frac (-385333942270599536725933314155789736259833960329072388573565111615856467753705703464556788744055) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-385333942270599536725933314155789736259833960329072388573565111615856467753705703464556788744055 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70102238243119433182309782989439430045629415277440469019678807946517394483007432447293192080162953 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082P02AtanDown ^ 2)) * q11EdgeS002G023082P02AtanH2)) = N3.frac (70102238243119433182309782989439430045629415277440469019678807946517394483007432447293192080162953) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70102238243119433182309782989439430045629415277440469019678807946517394483007432447293192080162953 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70102238243119433182309782989439430045629415277440469019678807946517394483007432447293192080162953 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082P02AtanDown ^ 2)) * q11EdgeS002G023082P02AtanH2)) = q11EdgeS002G023082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P02AtanDown ^ 2) 1 4 q11EdgeS002G023082P02AtanH2 q11EdgeS002G023082P02AtanH1 q11EdgeS002G023082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7c44ab3e21d1fd6c : q11EdgeS002G023082P02AtanH0 = N3.frac (254865526882626638803025802616550475639002950943906321139722582479397365912877476687401181125930504587605637266052884243799) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G023082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P02AtanH0_exact : hsum (-q11EdgeS002G023082P02AtanDown ^ 2) 0 6 = q11EdgeS002G023082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G023082P02AtanDown = N3.frac (105293979665) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105293979665 : Int) * (105293979665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11086822153693433512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P02AtanDown ^ 2) = (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) := pow_two q11EdgeS002G023082P02AtanDown
  have hBridge8 : (q11EdgeS002G023082P02AtanDown ^ 2) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P02AtanDown ^ 2)) = N3.frac (-11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P02AtanH0 = N3.frac (254865526882626638803025802616550475639002950943906321139722582479397365912877476687401181125930504587605637266052884243799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c44ab3e21d1fd6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P02AtanH1 = N3.frac (70102238243119433182309782989439430045629415277440469019678807946517394483007432447293192080162953) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b03092f27adbe7ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11086822153693433512225 : Int) * (70102238243119433182309782989439430045629415277440469019678807946517394483007432447293192080162953 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-777211047977311572910195411747699919637922546186806630512693818126748666789801580933708848803140724548776759249117600425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P02AtanDown ^ 2)) * q11EdgeS002G023082P02AtanH1) = N3.frac (-777211047977311572910195411747699919637922546186806630512693818126748666789801580933708848803140724548776759249117600425) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-777211047977311572910195411747699919637922546186806630512693818126748666789801580933708848803140724548776759249117600425 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (254865526882626638803025802616550475639002950943906321139722582479397365912877476687401181125930504587605637266052884243799 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082P02AtanDown ^ 2)) * q11EdgeS002G023082P02AtanH1)) = N3.frac (254865526882626638803025802616550475639002950943906321139722582479397365912877476687401181125930504587605637266052884243799) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (254865526882626638803025802616550475639002950943906321139722582479397365912877476687401181125930504587605637266052884243799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (254865526882626638803025802616550475639002950943906321139722582479397365912877476687401181125930504587605637266052884243799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082P02AtanDown ^ 2)) * q11EdgeS002G023082P02AtanH1)) = q11EdgeS002G023082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P02AtanDown ^ 2) 0 5 q11EdgeS002G023082P02AtanH1 q11EdgeS002G023082P02AtanH0 q11EdgeS002G023082P02AtanH1_exact hBridge33
theorem q11EdgeS002G023082P02AtanP0_exact : (q11EdgeS002G023082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G023082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G023082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7c244688401fcee5 : q11EdgeS002G023082P02AtanP1 = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G023082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P02AtanP1_exact : (q11EdgeS002G023082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G023082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G023082P02AtanP1 = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c244688401fcee5
  have hBridge2 : q11EdgeS002G023082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082P02AtanDown = N3.frac (105293979665) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105293979665 : Int) * (105293979665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11086822153693433512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P02AtanDown ^ 2) = (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) := pow_two q11EdgeS002G023082P02AtanDown
  have hBridge10 : (q11EdgeS002G023082P02AtanDown ^ 2) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11086822153693433512225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11086822153693433512225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P02AtanP0 * (q11EdgeS002G023082P02AtanDown ^ 2)) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11086822153693433512225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11086822153693433512225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P02AtanP0 * (q11EdgeS002G023082P02AtanDown ^ 2)) = q11EdgeS002G023082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P02AtanDown ^ 2) 0 q11EdgeS002G023082P02AtanP0 q11EdgeS002G023082P02AtanP1 q11EdgeS002G023082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_239783601983e20b : q11EdgeS002G023082P02AtanP2 = N3.frac (122917625467627503459418302676726699224450625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G023082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P02AtanP2_exact : (q11EdgeS002G023082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G023082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G023082P02AtanP2 = N3.frac (122917625467627503459418302676726699224450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_239783601983e20b
  have hBridge2 : q11EdgeS002G023082P02AtanP1 = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c244688401fcee5
  have hBridge3 : q11EdgeS002G023082P02AtanDown = N3.frac (105293979665) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105293979665 : Int) * (105293979665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11086822153693433512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P02AtanDown ^ 2) = (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) := pow_two q11EdgeS002G023082P02AtanDown
  have hBridge10 : (q11EdgeS002G023082P02AtanDown ^ 2) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11086822153693433512225 : Int) * (11086822153693433512225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (122917625467627503459418302676726699224450625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P02AtanP1 * (q11EdgeS002G023082P02AtanDown ^ 2)) = N3.frac (122917625467627503459418302676726699224450625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122917625467627503459418302676726699224450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (122917625467627503459418302676726699224450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P02AtanP1 * (q11EdgeS002G023082P02AtanDown ^ 2)) = q11EdgeS002G023082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P02AtanDown ^ 2) 1 q11EdgeS002G023082P02AtanP1 q11EdgeS002G023082P02AtanP2 q11EdgeS002G023082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b7e7d612877d7604 : q11EdgeS002G023082P02AtanP3 = N3.frac (1362765853113884790448337022371865537868777822314337605489846390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G023082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P02AtanP3_exact : (q11EdgeS002G023082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G023082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G023082P02AtanP3 = N3.frac (1362765853113884790448337022371865537868777822314337605489846390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b7e7d612877d7604
  have hBridge2 : q11EdgeS002G023082P02AtanP2 = N3.frac (122917625467627503459418302676726699224450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_239783601983e20b
  have hBridge3 : q11EdgeS002G023082P02AtanDown = N3.frac (105293979665) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105293979665 : Int) * (105293979665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11086822153693433512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P02AtanDown ^ 2) = (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) := pow_two q11EdgeS002G023082P02AtanDown
  have hBridge10 : (q11EdgeS002G023082P02AtanDown ^ 2) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122917625467627503459418302676726699224450625 : Int) * (11086822153693433512225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1362765853113884790448337022371865537868777822314337605489846390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P02AtanP2 * (q11EdgeS002G023082P02AtanDown ^ 2)) = N3.frac (1362765853113884790448337022371865537868777822314337605489846390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1362765853113884790448337022371865537868777822314337605489846390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1362765853113884790448337022371865537868777822314337605489846390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P02AtanP2 * (q11EdgeS002G023082P02AtanDown ^ 2)) = q11EdgeS002G023082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P02AtanDown ^ 2) 2 q11EdgeS002G023082P02AtanP2 q11EdgeS002G023082P02AtanP3 q11EdgeS002G023082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_40d45e29c9a9bfb6 : q11EdgeS002G023082P02AtanP4 = N3.frac (15108742650599949438497445284797053923014647487419481240561421483897562139851833062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G023082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P02AtanP4_exact : (q11EdgeS002G023082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G023082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G023082P02AtanP4 = N3.frac (15108742650599949438497445284797053923014647487419481240561421483897562139851833062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40d45e29c9a9bfb6
  have hBridge2 : q11EdgeS002G023082P02AtanP3 = N3.frac (1362765853113884790448337022371865537868777822314337605489846390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b7e7d612877d7604
  have hBridge3 : q11EdgeS002G023082P02AtanDown = N3.frac (105293979665) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105293979665 : Int) * (105293979665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11086822153693433512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P02AtanDown ^ 2) = (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) := pow_two q11EdgeS002G023082P02AtanDown
  have hBridge10 : (q11EdgeS002G023082P02AtanDown ^ 2) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1362765853113884790448337022371865537868777822314337605489846390625 : Int) * (11086822153693433512225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15108742650599949438497445284797053923014647487419481240561421483897562139851833062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P02AtanP3 * (q11EdgeS002G023082P02AtanDown ^ 2)) = N3.frac (15108742650599949438497445284797053923014647487419481240561421483897562139851833062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15108742650599949438497445284797053923014647487419481240561421483897562139851833062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15108742650599949438497445284797053923014647487419481240561421483897562139851833062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P02AtanP3 * (q11EdgeS002G023082P02AtanDown ^ 2)) = q11EdgeS002G023082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P02AtanDown ^ 2) 3 q11EdgeS002G023082P02AtanP3 q11EdgeS002G023082P02AtanP4 q11EdgeS002G023082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_41fbf4ec490fe87d : q11EdgeS002G023082P02AtanP5 = N3.frac (167507942733124366656922566359938071653340936805176855188945852243375631345221044736066266707920250404775390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G023082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P02AtanP5_exact : (q11EdgeS002G023082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G023082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G023082P02AtanP5 = N3.frac (167507942733124366656922566359938071653340936805176855188945852243375631345221044736066266707920250404775390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_41fbf4ec490fe87d
  have hBridge2 : q11EdgeS002G023082P02AtanP4 = N3.frac (15108742650599949438497445284797053923014647487419481240561421483897562139851833062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40d45e29c9a9bfb6
  have hBridge3 : q11EdgeS002G023082P02AtanDown = N3.frac (105293979665) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105293979665 : Int) * (105293979665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11086822153693433512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P02AtanDown ^ 2) = (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) := pow_two q11EdgeS002G023082P02AtanDown
  have hBridge10 : (q11EdgeS002G023082P02AtanDown ^ 2) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15108742650599949438497445284797053923014647487419481240561421483897562139851833062890625 : Int) * (11086822153693433512225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (167507942733124366656922566359938071653340936805176855188945852243375631345221044736066266707920250404775390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P02AtanP4 * (q11EdgeS002G023082P02AtanDown ^ 2)) = N3.frac (167507942733124366656922566359938071653340936805176855188945852243375631345221044736066266707920250404775390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167507942733124366656922566359938071653340936805176855188945852243375631345221044736066266707920250404775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (167507942733124366656922566359938071653340936805176855188945852243375631345221044736066266707920250404775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P02AtanP4 * (q11EdgeS002G023082P02AtanDown ^ 2)) = q11EdgeS002G023082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P02AtanDown ^ 2) 4 q11EdgeS002G023082P02AtanP4 q11EdgeS002G023082P02AtanP5 q11EdgeS002G023082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8688517e332d6bd5 : q11EdgeS002G023082P02AtanP6 = N3.frac (1857130770413214216211078254943612481315194125193477721655863432625272635415027728995316954333690892198587745233863392658340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G023082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P02AtanP6_exact : (q11EdgeS002G023082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G023082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G023082P02AtanP6 = N3.frac (1857130770413214216211078254943612481315194125193477721655863432625272635415027728995316954333690892198587745233863392658340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8688517e332d6bd5
  have hBridge2 : q11EdgeS002G023082P02AtanP5 = N3.frac (167507942733124366656922566359938071653340936805176855188945852243375631345221044736066266707920250404775390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_41fbf4ec490fe87d
  have hBridge3 : q11EdgeS002G023082P02AtanDown = N3.frac (105293979665) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105293979665 : Int) * (105293979665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11086822153693433512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P02AtanDown ^ 2) = (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanDown) := pow_two q11EdgeS002G023082P02AtanDown
  have hBridge10 : (q11EdgeS002G023082P02AtanDown ^ 2) = N3.frac (11086822153693433512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167507942733124366656922566359938071653340936805176855188945852243375631345221044736066266707920250404775390625 : Int) * (11086822153693433512225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1857130770413214216211078254943612481315194125193477721655863432625272635415027728995316954333690892198587745233863392658340087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P02AtanP5 * (q11EdgeS002G023082P02AtanDown ^ 2)) = N3.frac (1857130770413214216211078254943612481315194125193477721655863432625272635415027728995316954333690892198587745233863392658340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1857130770413214216211078254943612481315194125193477721655863432625272635415027728995316954333690892198587745233863392658340087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1857130770413214216211078254943612481315194125193477721655863432625272635415027728995316954333690892198587745233863392658340087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P02AtanP5 * (q11EdgeS002G023082P02AtanDown ^ 2)) = q11EdgeS002G023082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P02AtanDown ^ 2) 5 q11EdgeS002G023082P02AtanP5 q11EdgeS002G023082P02AtanP6 q11EdgeS002G023082P02AtanP5_exact hBridge19
def q11EdgeS002G023082P02AtanSeries : QI := ⟨((421752477716798319340999475998976100951721656791346761673616700003258029162805431679365925459524958344462035261928468734040044141980923208860805439420189410605 : Rat) / (1287 * 2 ^ 520)), ((421752477720854727573792034683507362187515965597674397447275900476881867446695051893005781048549176617890178022531821647820592242969083877518437399345224710867 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS002G023082P02AtanShifted : QI := ⟨((421752477716798319340999475998976100951721656791346761673616700003258029162805431679365925459524958344462035261928468734040044141980923208860805439420189410605 : Rat) / (1287 * 2 ^ 520)), ((421752477720854727573792034683507362187515965597674397447275900476881867446695051893005781048549176617890178022531821647820592242969083877518437399345224710867 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS002G023082P02AtanPositive : QI := ⟨((621532063081992080752101991668164724206023381443285899333906816463578896359115192916330646965719903164179066696675530312590692710318217907014157810443874282350930982127999901 : Rat) / (122737884521484375 * 2 ^ 520)), ((621532063082378929989055731326139110229902296717655331635449442706391522572056964079657801199805575220485188370682143371102426622108135884289250121951492576278024195784107107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G023082P02AtanValue : QI := ⟨((1622134963739 : Rat) / 1099511627776), ((1622134963741 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_54738055d4a09d58 : q11EdgeS002G023082P02AtanSeries.lo = N3.frac (421752477716798319340999475998976100951721656791346761673616700003258029162805431679365925459524958344462035261928468734040044141980923208860805439420189410605) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_701c8a11c0748218 : q11EdgeS002G023082P02AtanSeries.hi = N3.frac (421752477720854727573792034683507362187515965597674397447275900476881867446695051893005781048549176617890178022531821647820592242969083877518437399345224710867) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P02AtanSeries_exact : atser q11EdgeS002G023082P02AtanRatio = q11EdgeS002G023082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G023082P02AtanRatio q11EdgeS002G023082P02AtanDown q11EdgeS002G023082P02AtanUp q11EdgeS002G023082P02AtanH0 q11EdgeS002G023082P02AtanP6 q11EdgeS002G023082P02AtanSeries
    q11EdgeS002G023082P02AtanDown_exact q11EdgeS002G023082P02AtanUp_exact q11EdgeS002G023082P02AtanH0_exact q11EdgeS002G023082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P02AtanDown = N3.frac (105293979665) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G023082P02AtanUp = N3.frac (52646989833) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G023082P02AtanH0 = N3.frac (254865526882626638803025802616550475639002950943906321139722582479397365912877476687401181125930504587605637266052884243799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c44ab3e21d1fd6c
  have hBridge7 : q11EdgeS002G023082P02AtanP6 = N3.frac (1857130770413214216211078254943612481315194125193477721655863432625272635415027728995316954333690892198587745233863392658340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8688517e332d6bd5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (105293979665 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105293979665 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G023082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (105293979665 : Int) * (254865526882626638803025802616550475639002950943906321139722582479397365912877476687401181125930504587605637266052884243799 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (26835805604888800147913098801177369574379254597562664733750909223326951527885085191959731527170708354250537181331138588381170808347335 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanH0) = N3.frac (26835805604888800147913098801177369574379254597562664733750909223326951527885085191959731527170708354250537181331138588381170808347335) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (105293979665 : Int) * (1857130770413214216211078254943612481315194125193477721655863432625272635415027728995316954333690892198587745233863392658340087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (195544689575134761329018187123756418329242242673649507414663014402862554438470888532244034269841382427553805188372612735955171507009781494140625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanP6) = N3.frac (195544689575134761329018187123756418329242242673649507414663014402862554438470888532244034269841382427553805188372612735955171507009781494140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (195544689575134761329018187123756418329242242673649507414663014402862554438470888532244034269841382427553805188372612735955171507009781494140625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (195544689575134761329018187123756418329242242673649507414663014402862554438470888532244034269841382427553805188372612735955171507009781494140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanP6) / (13 : Rat)) = N3.frac (195544689575134761329018187123756418329242242673649507414663014402862554438470888532244034269841382427553805188372612735955171507009781494140625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((26835805604888800147913098801177369574379254597562664733750909223326951527885085191959731527170708354250537181331138588381170808347335 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (195544689575134761329018187123756418329242242673649507414663014402862554438470888532244034269841382427553805188372612735955171507009781494140625 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (421752477716798319340999475998976100951721656791346761673616700003258029162805431679365925459524958344462035261928468734040044141980923208860805439420189410605 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanH0) - ((q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanP6) / (13 : Rat))) = N3.frac (421752477716798319340999475998976100951721656791346761673616700003258029162805431679365925459524958344462035261928468734040044141980923208860805439420189410605) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((26835805604888800147913098801177369574379254597562664733750909223326951527885085191959731527170708354250537181331138588381170808347335 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (195544689575134761329018187123756418329242242673649507414663014402862554438470888532244034269841382427553805188372612735955171507009781494140625 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (421752477716837037189535352681719246552772160562175951637666082605726132439657198465144742695454342663247463855649124387467341919302642332819193376156029254355 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanH0) + ((q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanP6) / (13 : Rat))) = N3.frac (421752477716837037189535352681719246552772160562175951637666082605726132439657198465144742695454342663247463855649124387467341919302642332819193376156029254355) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52646989833 : Int) * 1099511627776 - (105293979665 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G023082P02AtanUp - q11EdgeS002G023082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((421752477716837037189535352681719246552772160562175951637666082605726132439657198465144742695454342663247463855649124387467341919302642332819193376156029254355 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (421752477720854727573792034683507362187515965597674397447275900476881867446695051893005781048549176617890178022531821647820592242969083877518437399345224710867 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanH0) + ((q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G023082P02AtanUp - q11EdgeS002G023082P02AtanDown)) = N3.frac (421752477720854727573792034683507362187515965597674397447275900476881867446695051893005781048549176617890178022531821647820592242969083877518437399345224710867) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G023082P02AtanSeries.lo = N3.frac (421752477716798319340999475998976100951721656791346761673616700003258029162805431679365925459524958344462035261928468734040044141980923208860805439420189410605) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54738055d4a09d58
  have hBridge52 : q11EdgeS002G023082P02AtanSeries.hi = N3.frac (421752477720854727573792034683507362187515965597674397447275900476881867446695051893005781048549176617890178022531821647820592242969083877518437399345224710867) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_701c8a11c0748218
  have hInt53 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (421752477716798319340999475998976100951721656791346761673616700003258029162805431679365925459524958344462035261928468734040044141980923208860805439420189410605 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (421752477716798319340999475998976100951721656791346761673616700003258029162805431679365925459524958344462035261928468734040044141980923208860805439420189410605 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanH0) - ((q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanP6) / (13 : Rat))) = q11EdgeS002G023082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (421752477720854727573792034683507362187515965597674397447275900476881867446695051893005781048549176617890178022531821647820592242969083877518437399345224710867 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (421752477720854727573792034683507362187515965597674397447275900476881867446695051893005781048549176617890178022531821647820592242969083877518437399345224710867 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanH0) + ((q11EdgeS002G023082P02AtanDown * q11EdgeS002G023082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G023082P02AtanUp - q11EdgeS002G023082P02AtanDown)) = q11EdgeS002G023082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_64cc114345f138ce : q11EdgeS002G023082P02AtanShifted.lo = N3.frac (421752477716798319340999475998976100951721656791346761673616700003258029162805431679365925459524958344462035261928468734040044141980923208860805439420189410605) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bfdb4b57174aa8fe : q11EdgeS002G023082P02AtanShifted.hi = N3.frac (421752477720854727573792034683507362187515965597674397447275900476881867446695051893005781048549176617890178022531821647820592242969083877518437399345224710867) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P02AtanShifted_exact : atanS q11EdgeS002G023082P02AtanReduced = q11EdgeS002G023082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G023082P02AtanReduced q11EdgeS002G023082P02AtanRatio q11EdgeS002G023082P02AtanIndex q11EdgeS002G023082P02AtanSeries q11EdgeS002G023082P02AtanShifted
    q11EdgeS002G023082P02AtanIndex_exact q11EdgeS002G023082P02AtanRatio_exact q11EdgeS002G023082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P02AtanSeries.lo = N3.frac (421752477716798319340999475998976100951721656791346761673616700003258029162805431679365925459524958344462035261928468734040044141980923208860805439420189410605) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54738055d4a09d58
  have hBridge5 : q11EdgeS002G023082P02AtanSeries.hi = N3.frac (421752477720854727573792034683507362187515965597674397447275900476881867446695051893005781048549176617890178022531821647820592242969083877518437399345224710867) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_701c8a11c0748218
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (421752477716798319340999475998976100951721656791346761673616700003258029162805431679365925459524958344462035261928468734040044141980923208860805439420189410605 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (421752477716798319340999475998976100951721656791346761673616700003258029162805431679365925459524958344462035261928468734040044141980923208860805439420189410605 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G023082P02AtanSeries.lo) = N3.frac (421752477716798319340999475998976100951721656791346761673616700003258029162805431679365925459524958344462035261928468734040044141980923208860805439420189410605) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (421752477720854727573792034683507362187515965597674397447275900476881867446695051893005781048549176617890178022531821647820592242969083877518437399345224710867 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (421752477720854727573792034683507362187515965597674397447275900476881867446695051893005781048549176617890178022531821647820592242969083877518437399345224710867 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G023082P02AtanSeries.hi) = N3.frac (421752477720854727573792034683507362187515965597674397447275900476881867446695051893005781048549176617890178022531821647820592242969083877518437399345224710867) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G023082P02AtanShifted.lo = N3.frac (421752477716798319340999475998976100951721656791346761673616700003258029162805431679365925459524958344462035261928468734040044141980923208860805439420189410605) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64cc114345f138ce
  have hBridge17 : q11EdgeS002G023082P02AtanShifted.hi = N3.frac (421752477720854727573792034683507362187515965597674397447275900476881867446695051893005781048549176617890178022531821647820592242969083877518437399345224710867) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfdb4b57174aa8fe
  have hInt18 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (421752477716798319340999475998976100951721656791346761673616700003258029162805431679365925459524958344462035261928468734040044141980923208860805439420189410605 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (421752477716798319340999475998976100951721656791346761673616700003258029162805431679365925459524958344462035261928468734040044141980923208860805439420189410605 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G023082P02AtanSeries.lo) = q11EdgeS002G023082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (421752477720854727573792034683507362187515965597674397447275900476881867446695051893005781048549176617890178022531821647820592242969083877518437399345224710867 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (421752477720854727573792034683507362187515965597674397447275900476881867446695051893005781048549176617890178022531821647820592242969083877518437399345224710867 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G023082P02AtanSeries.hi) = q11EdgeS002G023082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G023082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_027732ac02d665af : q11EdgeS002G023082P02AtanPositive.lo = N3.frac (621532063081992080752101991668164724206023381443285899333906816463578896359115192916330646965719903164179066696675530312590692710318217907014157810443874282350930982127999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a837c15db684f28a : q11EdgeS002G023082P02AtanPositive.hi = N3.frac (621532063082378929989055731326139110229902296717655331635449442706391522572056964079657801199805575220485188370682143371102426622108135884289250121951492576278024195784107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P02AtanPositive_exact : atanP q11EdgeS002G023082P02AtanMagnitude = q11EdgeS002G023082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G023082P02AtanMagnitude q11EdgeS002G023082P02AtanReduced q11EdgeS002G023082P02AtanShifted q11EdgeS002G023082P02AtanPositive
    q11EdgeS002G023082P02AtanReduced_exact q11EdgeS002G023082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P02AtanMagnitude = N3.frac (9511426662469047255709) (910855274550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt7 : (1 : Int) * 910855274550000000000 < (9511426662469047255709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8600571387919047255708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G023082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G023082P02AtanShifted.lo = N3.frac (421752477716798319340999475998976100951721656791346761673616700003258029162805431679365925459524958344462035261928468734040044141980923208860805439420189410605) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64cc114345f138ce
  have hBridge24 : q11EdgeS002G023082P02AtanShifted.hi = N3.frac (421752477720854727573792034683507362187515965597674397447275900476881867446695051893005781048549176617890178022531821647820592242969083877518437399345224710867) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfdb4b57174aa8fe
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (421752477720854727573792034683507362187515965597674397447275900476881867446695051893005781048549176617890178022531821647820592242969083877518437399345224710867 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (621532063081992080752101991668164724206023381443285899333906816463578896359115192916330646965719903164179066696675530312590692710318217907014157810443874282350930982127999901 : Int) * 100000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082P02AtanShifted.hi) = N3.frac (621532063081992080752101991668164724206023381443285899333906816463578896359115192916330646965719903164179066696675530312590692710318217907014157810443874282350930982127999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (421752477716798319340999475998976100951721656791346761673616700003258029162805431679365925459524958344462035261928468734040044141980923208860805439420189410605 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (621532063082378929989055731326139110229902296717655331635449442706391522572056964079657801199805575220485188370682143371102426622108135884289250121951492576278024195784107107 : Int) * 200000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082P02AtanShifted.lo) = N3.frac (621532063082378929989055731326139110229902296717655331635449442706391522572056964079657801199805575220485188370682143371102426622108135884289250121951492576278024195784107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G023082P02AtanPositive.lo = N3.frac (621532063081992080752101991668164724206023381443285899333906816463578896359115192916330646965719903164179066696675530312590692710318217907014157810443874282350930982127999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_027732ac02d665af
  have hBridge46 : q11EdgeS002G023082P02AtanPositive.hi = N3.frac (621532063082378929989055731326139110229902296717655331635449442706391522572056964079657801199805575220485188370682143371102426622108135884289250121951492576278024195784107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a837c15db684f28a
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (621532063081992080752101991668164724206023381443285899333906816463578896359115192916330646965719903164179066696675530312590692710318217907014157810443874282350930982127999901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (621532063081992080752101991668164724206023381443285899333906816463578896359115192916330646965719903164179066696675530312590692710318217907014157810443874282350930982127999901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082P02AtanShifted.hi) = q11EdgeS002G023082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (621532063082378929989055731326139110229902296717655331635449442706391522572056964079657801199805575220485188370682143371102426622108135884289250121951492576278024195784107107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (621532063082378929989055731326139110229902296717655331635449442706391522572056964079657801199805575220485188370682143371102426622108135884289250121951492576278024195784107107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082P02AtanShifted.lo) = q11EdgeS002G023082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G023082P02AtanValue_exact : atanI q11EdgeS002G023082P02AtanArgument = q11EdgeS002G023082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G023082P02AtanArgument q11EdgeS002G023082P02AtanMagnitude q11EdgeS002G023082P02AtanPositive q11EdgeS002G023082P02AtanValue
    q11EdgeS002G023082P02AtanMagnitude_exact q11EdgeS002G023082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P02AtanArgument = N3.frac (9511426662469047255709) (910855274550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt7 : (0 : Int) * 910855274550000000000 ≤ (9511426662469047255709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9511426662469047255709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G023082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082P02AtanPositive.lo = N3.frac (621532063081992080752101991668164724206023381443285899333906816463578896359115192916330646965719903164179066696675530312590692710318217907014157810443874282350930982127999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_027732ac02d665af
  have hBridge10 : q11EdgeS002G023082P02AtanPositive.hi = N3.frac (621532063082378929989055731326139110229902296717655331635449442706391522572056964079657801199805575220485188370682143371102426622108135884289250121951492576278024195784107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a837c15db684f28a
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1622134963739 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (621532063081992080752101991668164724206023381443285899333906816463578896359115192916330646965719903164179066696675530312590692710318217907014157810443874282350930982127999901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 197912976754432208073527255618785749549306780991289833595419312289839741242335746817472961552483647823340122312310873367511604546474178433598124356911555428587535535676850176 rfl
  have hInt13 : (621532063081992080752101991668164724206023381443285899333906816463578896359115192916330646965719903164179066696675530312590692710318217907014157810443874282350930982127999901 : Int) * 1099511627776 < ((1622134963739 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 223372394481801250597170258362926261340975050334452604811080286784132678354945868396003899329860217201978993934906107771374656370981271652365257143841135771412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G023082P02AtanPositive.lo) = N3.frac (1622134963739) 1099511627776 := root129_rdn_cert (1622134963739 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1622134963741 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (621532063082378929989055731326139110229902296717655331635449442706391522572056964079657801199805575220485188370682143371102426622108135884289250121951492576278024195784107107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 201972839745108572352772417666364277506149111511714451273805381172920530939390639545343926338200750338546157817908377576938056568280852714038589836813139043696921888300204031 rfl
  have hInt17 : (621532063082378929989055731326139110229902296717655331635449442706391522572056964079657801199805575220485188370682143371102426622108135884289250121951492576278024195784107107 : Int) * 1099511627776 ≤ (1622134963741 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 219312531491124886317925096315347733384132719814027987132694217901051888657890975668132934544143114686772958429308603561948204349174597371924791663939552156303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G023082P02AtanPositive.hi) = N3.frac (1622134963741) 1099511627776 := root129_rup_cert (1622134963741 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G023082P02AtanValue.lo = N3.frac (1622134963739) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G023082P02AtanValue.hi = N3.frac (1622134963741) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1622134963739 : Int) * 1099511627776 = (1622134963739 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G023082P02AtanPositive.lo) = q11EdgeS002G023082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1622134963741 : Int) * 1099511627776 = (1622134963741 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G023082P02AtanPositive.hi) = q11EdgeS002G023082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G023082P02 : EV := ⟨⟨((-14120644269 : Rat) / 34359738368), ((-451860616605 : Rat) / 1099511627776)⟩, ⟨((705130114319 : Rat) / 1099511627776), ((44070632145 : Rat) / 68719476736)⟩, ⟨((1622134963739 : Rat) / 1099511627776), ((1622134963741 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G023082P02AtU_exact : edge q11EdgeS002G023082P02U q11EdgeS002G023082Y = q11EdgeS002G023082P02 := by
  refine q11Edge082_exact q11EdgeS002G023082P02U q11EdgeS002G023082Y q11EdgeS002G023082P02LogArgument q11EdgeS002G023082P02AtanArgument q11EdgeS002G023082P02LogValue q11EdgeS002G023082P02AtanValue q11EdgeS002G023082P02
    q11EdgeS002G023082P02LogArgument_exact q11EdgeS002G023082P02AtanArgument_exact q11EdgeS002G023082P02LogValue_exact q11EdgeS002G023082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P02U = N3.frac (9511426662469047255709) (5031641552646805205000) := rfl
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
  have hInt18 : (0 : Int) * 5031641552646805205000 ≤ (9511426662469047255709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9511426662469047255709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G023082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006328310529361041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006328310529361040 rfl
  have hInt22 : (0 : Int) * 1006328310529361041 ≤ (182171054910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182171054910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G023082P02LogValue.lo = N3.frac (705130114319) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G023082P02LogValue.hi = N3.frac (44070632145) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (705130114319 : Int) * (1099511627776 : Int) = (705130114319 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P02LogValue.lo) = N3.frac (705130114319) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (44070632145 : Int) * (68719476736 : Int) = (44070632145 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P02LogValue.hi) = N3.frac (44070632145) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G023082P02AtanValue.lo = N3.frac (1622134963739) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G023082P02AtanValue.hi = N3.frac (1622134963741) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((705130114319 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-394381513457 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P02LogValue.lo) - (1 : Rat)) = N3.frac (-394381513457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9511426662469047255709 : Int) * (-394381513457 : Int) * (5532348393936048792155539374080000 : Int) = (-3751130842279805157123367903576013 : Int) * 5031641552646805205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P02LogValue.lo) - (1 : Rat))) = N3.frac (-3751130842279805157123367903576013) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (182171054910000000 : Int) * (1622134963739 : Int) * (8644294365525076237743030272 : Int) = (2308640918365064280535078125 : Int) * 1006328310529361041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G023082Y * q11EdgeS002G023082P02AtanValue.lo) = N3.frac (2308640918365064280535078125) (8644294365525076237743030272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3751130842279805157123367903576013 : Int) * 8644294365525076237743030272 + (2308640918365064280535078125 : Int) * 5532348393936048792155539374080000) * (5532348393936048792155539374080000 : Int) = (-2273600654526164017580917903576013 : Int) * 5532348393936048792155539374080000 * 8644294365525076237743030272 := rfl
  have hBridge57 : ((q11EdgeS002G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P02AtanValue.lo)) = N3.frac (-2273600654526164017580917903576013) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((44070632145 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-24648844591 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P02LogValue.hi) - (1 : Rat)) = N3.frac (-24648844591) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (345771774621003049509721210880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9511426662469047255709 : Int) * (-24648844591 : Int) * (345771774621003049509721210880000 : Int) = (-234445677641893358153806178520019 : Int) * 5031641552646805205000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS002G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P02LogValue.hi) - (1 : Rat))) = N3.frac (-234445677641893358153806178520019) (345771774621003049509721210880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (182171054910000000 : Int) * (1622134963741 : Int) * (8644294365525076237743030272 : Int) = (2308640918367910703268046875 : Int) * 1006328310529361041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G023082Y * q11EdgeS002G023082P02AtanValue.hi) = N3.frac (2308640918367910703268046875) (8644294365525076237743030272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (345771774621003049509721210880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (345771774621003049509721210880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-234445677641893358153806178520019 : Int) * 8644294365525076237743030272 + (2308640918367910703268046875 : Int) * 345771774621003049509721210880000) * (345771774621003049509721210880000 : Int) = (-142100040907176930023084303520019 : Int) * 345771774621003049509721210880000 * 8644294365525076237743030272 := rfl
  have hBridge77 : ((q11EdgeS002G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P02AtanValue.hi)) = N3.frac (-142100040907176930023084303520019) (345771774621003049509721210880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5532348393936048792155539374080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-451860616608 : Int) * 5532348393936048792155539374080000 ≤ (-2273600654526164017580917903576013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3579874391020729057527707742502912 rfl
  have hInt80 : (-2273600654526164017580917903576013 : Int) * 1099511627776 < ((-451860616608 : Int)+1) * 5532348393936048792155539374080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1952474002915319734627831631577087 rfl
  have hBridge81 : (rdn ((q11EdgeS002G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P02AtanValue.lo))) = N3.frac (-451860616608) 1099511627776 := root129_rdn_cert (-451860616608 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (345771774621003049509721210880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-451860616605 : Int)-1) * 345771774621003049509721210880000 < (-142100040907176930023084303520019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311005859153104520022418580832255 rfl
  have hInt84 : (-142100040907176930023084303520019 : Int) * 1099511627776 ≤ (-451860616605 : Int) * 345771774621003049509721210880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34765915467898529487302630047744 rfl
  have hBridge85 : (rup ((q11EdgeS002G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P02AtanValue.hi))) = N3.frac (-451860616605) 1099511627776 := root129_rup_cert (-451860616605 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G023082P02.g.lo = N3.frac (-14120644269) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-451860616608 : Int) * 34359738368 = (-14120644269 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P02AtanValue.lo))) = q11EdgeS002G023082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G023082P02.g.hi = N3.frac (-451860616605) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-451860616605 : Int) * 1099511627776 = (-451860616605 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P02AtanValue.hi))) = q11EdgeS002G023082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G023082P02.l.lo = N3.frac (705130114319) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (705130114319 : Int) * 1099511627776 = (705130114319 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P02LogValue.lo) = q11EdgeS002G023082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G023082P02.l.hi = N3.frac (44070632145) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (44070632145 : Int) * 68719476736 = (44070632145 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P02LogValue.hi) = q11EdgeS002G023082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G023082P02.a.lo = N3.frac (1622134963739) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1622134963739 : Int) * 1099511627776 = (1622134963739 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G023082P02AtanValue.lo = q11EdgeS002G023082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G023082P02.a.hi = N3.frac (1622134963741) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1622134963741 : Int) * 1099511627776 = (1622134963741 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G023082P02AtanValue.hi = q11EdgeS002G023082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G023082P02_exact : edge (q11EdgeS002G023082X - pinnedEdge 2) q11EdgeS002G023082Y = q11EdgeS002G023082P02 := by
  rw [q11EdgeS002G023082P02U_exact]
  exact q11EdgeS002G023082P02AtU_exact

end Li2Lean.P0.Q11Data
end
