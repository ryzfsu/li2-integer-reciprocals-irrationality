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
def q11EdgeS002G023082F01U : Rat := ((19574709767762657665709 : Rat) / 5031641552646805205000)
def q11EdgeS002G023082F01LogArgument : Rat := ((383998919823318355082946913274670700794472681 : Rat) / 25317416714321952595474113293215092025000000)
def q11EdgeS002G023082F01AtanArgument : Rat := ((19574709767762657665709 : Rat) / 910855274550000000000)
theorem q11EdgeS002G023082F01U_exact : q11EdgeS002G023082X + frequencyEdge 1 = q11EdgeS002G023082F01U := by
  have hBridge1 : q11EdgeS002G023082X = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027247438792449858209 : Int) * 2 + (3 : Int) * 5031641552646805205000) * (5031641552646805205000 : Int) = (19574709767762657665709 : Int) * 5031641552646805205000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G023082X + frequencyEdge 1) = N3.frac (19574709767762657665709) (5031641552646805205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G023082F01U = N3.frac (19574709767762657665709) (5031641552646805205000) := rfl
  have hInt9 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19574709767762657665709 : Int) * 5031641552646805205000 = (19574709767762657665709 : Int) * 5031641552646805205000 := rfl
  have hBridge12 : (q11EdgeS002G023082X + frequencyEdge 1) = q11EdgeS002G023082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G023082F01LogArgument_exact : q11EdgeS002G023082F01U ^ 2 + q11EdgeS002G023082Y ^ 2 = q11EdgeS002G023082F01LogArgument := by
  have hBridge1 : q11EdgeS002G023082F01U = N3.frac (19574709767762657665709) (5031641552646805205000) := rfl
  have hInt2 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19574709767762657665709 : Int) * (19574709767762657665709 : Int) * (25317416714321952595474113293215092025000000 : Int) = (383169262492142799205244413274670700794472681 : Int) * 5031641552646805205000 * 5031641552646805205000 := rfl
  have hBridge6 : (q11EdgeS002G023082F01U * q11EdgeS002G023082F01U) = N3.frac (383169262492142799205244413274670700794472681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F01U ^ 2) = (q11EdgeS002G023082F01U * q11EdgeS002G023082F01U) := pow_two q11EdgeS002G023082F01U
  have hBridge8 : (q11EdgeS002G023082F01U ^ 2) = N3.frac (383169262492142799205244413274670700794472681) (25317416714321952595474113293215092025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((383169262492142799205244413274670700794472681 : Int) * 1012696668572878103818964531728603681 + (33186293247022235108100000000000000 : Int) * 25317416714321952595474113293215092025000000) * (25317416714321952595474113293215092025000000 : Int) = (383998919823318355082946913274670700794472681 : Int) * 25317416714321952595474113293215092025000000 * 1012696668572878103818964531728603681 := rfl
  have hBridge21 : ((q11EdgeS002G023082F01U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = N3.frac (383998919823318355082946913274670700794472681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G023082F01LogArgument = N3.frac (383998919823318355082946913274670700794472681) (25317416714321952595474113293215092025000000) := rfl
  have hInt23 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (383998919823318355082946913274670700794472681 : Int) * 25317416714321952595474113293215092025000000 = (383998919823318355082946913274670700794472681 : Int) * 25317416714321952595474113293215092025000000 := rfl
  have hBridge26 : ((q11EdgeS002G023082F01U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = q11EdgeS002G023082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G023082F01AtanArgument_exact : q11EdgeS002G023082F01U / q11EdgeS002G023082Y = q11EdgeS002G023082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G023082F01U = N3.frac (19574709767762657665709) (5031641552646805205000) := rfl
  have hBridge2 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (182171054910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19574709767762657665709 : Int) * 1006328310529361041 * (910855274550000000000 : Int) = (19574709767762657665709 : Int) * 5031641552646805205000 * (182171054910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G023082F01U / q11EdgeS002G023082Y) = N3.frac (19574709767762657665709) (910855274550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G023082F01AtanArgument = N3.frac (19574709767762657665709) (910855274550000000000) := rfl
  have hInt10 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19574709767762657665709 : Int) * 910855274550000000000 = (19574709767762657665709 : Int) * 910855274550000000000 := rfl
  have hBridge13 : (q11EdgeS002G023082F01U / q11EdgeS002G023082Y) = q11EdgeS002G023082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G023082F01LogK : Int := 4
def q11EdgeS002G023082F01LogDown : Rat := ((521147262677 : Rat) / 549755813888)
def q11EdgeS002G023082F01LogUp : Rat := ((1042294525355 : Rat) / 1099511627776)
def q11EdgeS002G023082F01LogY : Rat := ((-28608551211 : Rat) / 1070903076565)
theorem q11EdgeS002G023082F01LogK_exact : logRed q11EdgeS002G023082F01LogArgument = q11EdgeS002G023082F01LogK := by
  have hBridge1 : q11EdgeS002G023082F01LogArgument = N3.frac (383998919823318355082946913274670700794472681) (25317416714321952595474113293215092025000000) := rfl
  have hInt2 : (25317416714321952595474113293215092025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2064898339254518516847944639501375541037721 : Int) * 383998919823318355082946913274670700794472681 + (-31319101027007561959588324222495360968459829 : Int) * 25317416714321952595474113293215092025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G023082F01LogArgument.num = (383998919823318355082946913274670700794472681 : Int) ∧ q11EdgeS002G023082F01LogArgument.den = (25317416714321952595474113293215092025000000 : Nat) := N3.canonical hInt2 (2064898339254518516847944639501375541037721) (-31319101027007561959588324222495360968459829) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 383998919823318355082946913274670700794472681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (383998919823318355082946913274670700794472681 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 383998919823318355082946913274670700794472681 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25317416714321952595474113293215092025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25317416714321952595474113293215092025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25317416714321952595474113293215092025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (405078667429151241527585812691441472400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (383998919823318355082946913274670700794472681 : Int) * 1 * (405078667429151241527585812691441472400000000 : Int) = (383998919823318355082946913274670700794472681 : Int) * 25317416714321952595474113293215092025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G023082F01LogArgument / pow2z (4 : Int)) = N3.frac (383998919823318355082946913274670700794472681) (405078667429151241527585812691441472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (405078667429151241527585812691441472400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405078667429151241527585812691441472399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (383998919823318355082946913274670700794472681 : Int) * 3 ≤ (4 : Int) * 405078667429151241527585812691441472400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468317910246649900861502510941753787216581957 rfl
  have hBridge42 : (q11EdgeS002G023082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (405078667429151241527585812691441472400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405078667429151241527585812691441472399999999 rfl
  have hInt45 : (2 : Int) * 405078667429151241527585812691441472400000000 ≤ (383998919823318355082946913274670700794472681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341839424611652582193669114441129157583418043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G023082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G023082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G023082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 383998919823318355082946913274670700794472681 : Int) - (Nat.log2 25317416714321952595474113293215092025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G023082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G023082F01LogDown_exact : rdn (q11EdgeS002G023082F01LogArgument / pow2z q11EdgeS002G023082F01LogK) = q11EdgeS002G023082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G023082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G023082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F01LogArgument = N3.frac (383998919823318355082946913274670700794472681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (405078667429151241527585812691441472400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383998919823318355082946913274670700794472681 : Int) * 1 * (405078667429151241527585812691441472400000000 : Int) = (383998919823318355082946913274670700794472681 : Int) * 25317416714321952595474113293215092025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F01LogArgument / pow2z q11EdgeS002G023082F01LogK) = N3.frac (383998919823318355082946913274670700794472681) (405078667429151241527585812691441472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (405078667429151241527585812691441472400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1042294525354 : Int) * 405078667429151241527585812691441472400000000 ≤ (383998919823318355082946913274670700794472681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64466208034855576897546087676422680272787456 rfl
  have hInt18 : (383998919823318355082946913274670700794472681 : Int) * 1099511627776 < ((1042294525354 : Int)+1) * 405078667429151241527585812691441472400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340612459394295664630039725015018792127212543 rfl
  have hBridge19 : (rdn (q11EdgeS002G023082F01LogArgument / pow2z q11EdgeS002G023082F01LogK)) = N3.frac (1042294525354) 1099511627776 := root129_rdn_cert (1042294525354 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082F01LogDown = N3.frac (521147262677) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1042294525354 : Int) * 549755813888 = (521147262677 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G023082F01LogArgument / pow2z q11EdgeS002G023082F01LogK)) = q11EdgeS002G023082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082F01LogUp_exact : rup (q11EdgeS002G023082F01LogArgument / pow2z q11EdgeS002G023082F01LogK) = q11EdgeS002G023082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G023082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G023082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F01LogArgument = N3.frac (383998919823318355082946913274670700794472681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (405078667429151241527585812691441472400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383998919823318355082946913274670700794472681 : Int) * 1 * (405078667429151241527585812691441472400000000 : Int) = (383998919823318355082946913274670700794472681 : Int) * 25317416714321952595474113293215092025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F01LogArgument / pow2z q11EdgeS002G023082F01LogK) = N3.frac (383998919823318355082946913274670700794472681) (405078667429151241527585812691441472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (405078667429151241527585812691441472400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1042294525355 : Int)-1) * 405078667429151241527585812691441472400000000 < (383998919823318355082946913274670700794472681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64466208034855576897546087676422680272787455 rfl
  have hInt18 : (383998919823318355082946913274670700794472681 : Int) * 1099511627776 ≤ (1042294525355 : Int) * 405078667429151241527585812691441472400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340612459394295664630039725015018792127212544 rfl
  have hBridge19 : (rup (q11EdgeS002G023082F01LogArgument / pow2z q11EdgeS002G023082F01LogK)) = N3.frac (1042294525355) 1099511627776 := root129_rup_cert (1042294525355 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082F01LogUp = N3.frac (1042294525355) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1042294525355 : Int) * 1099511627776 = (1042294525355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G023082F01LogArgument / pow2z q11EdgeS002G023082F01LogK)) = q11EdgeS002G023082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082F01LogY_exact : logCoordinate q11EdgeS002G023082F01LogDown = q11EdgeS002G023082F01LogY := by
  have hBridge1 : q11EdgeS002G023082F01LogDown = N3.frac (521147262677) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((521147262677 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-28608551211 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G023082F01LogDown - (1 : Rat)) = N3.frac (-28608551211) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((521147262677 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1070903076565 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G023082F01LogDown + (1 : Rat)) = N3.frac (1070903076565) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-28608551211 : Int) * 549755813888 * (1070903076565 : Int) = (-28608551211 : Int) * 549755813888 * (1070903076565 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G023082F01LogDown - (1 : Rat)) / (q11EdgeS002G023082F01LogDown + (1 : Rat))) = N3.frac (-28608551211) (1070903076565) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G023082F01LogDown = ((q11EdgeS002G023082F01LogDown - (1 : Rat)) / (q11EdgeS002G023082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G023082F01LogDown = N3.frac (-28608551211) (1070903076565) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G023082F01LogY = N3.frac (-28608551211) (1070903076565) := rfl
  have hInt23 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-28608551211 : Int) * 1070903076565 = (-28608551211 : Int) * 1070903076565 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G023082F01LogDown = q11EdgeS002G023082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G023082F01LogH0 : Rat := ((21827183140548400286086853468430032801703808019766936690822350487317282098665301421659199811958717783297870715307635579876 : Rat) / 21821989755678703165980302451233990637155979446705127024658389849082893847062528433225214903623477426681728874212294921875)
def q11EdgeS002G023082F01LogH1 : Rat := ((19036190106299813109022486425188873763891514352271479938270882655068835789966774121428897882581643 : Rat) / 57084114659978593424466351347677634553319225174219586693984916631856662794585075860675867262890625)
def q11EdgeS002G023082F01LogH2 : Rat := ((3320053862483604494311515558209620399263014743082680483941353578777013536 : Rat) / 16591806822166125908753239838212405163453297170335214879893194506504671875)
def q11EdgeS002G023082F01LogH3 : Rat := ((2067932921715813340682545166158253679172314435841 : Rat) / 14467495305681682135772381290590880135839996606875)
def q11EdgeS002G023082F01LogH4 : Rat := ((12622533436181736460290164 : Rat) / 113536506540241842967723275)
def q11EdgeS002G023082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082F01LogP1 : Rat := ((818449202392409566521 : Rat) / 1146833399396382252199225)
def q11EdgeS002G023082F01LogP2 : Rat := ((669859096896771397306542000381199124043441 : Rat) / 1315226845971062012342943753690080012349090600625)
def q11EdgeS002G023082F01LogP3 : Rat := ((548245643570462344345374849892967732203519864808153591583238761 : Rat) / 1508346074742375082613930894382945923950299742757746807263017682409515625)
def q11EdgeS002G023082F01LogP4 : Rat := ((448711209695358171841033057549891206191475445983604832424515754215486718293255120481 : Rat) / 1729821656362987679529283374172049531918764399218775354363179291874444327108638662444723250390625)
def q11EdgeS002G023082F01LogP5 : Rat := ((367247331679699130137141409485303343528214592520182191265030167038758313193747976890577388948012839016601 : Rat) / 1983817250516245742361845677384908239741452676973193365878035440825717622460229857565928627602134311516520806746572265625)
def q11EdgeS002G023082F01LogP6 : Rat := ((300573285693990438891262183627218180016805940486996922319386653337052844977956474961651304002696926225385287565248954332815121 : Rat) / 2275107881190730559143417407785690994386131158689897633586711843612801201267626451278995079298622233384791890694816863780791575028265547119140625)
theorem q11EdgeS002G023082F01LogH6_exact : hsum (q11EdgeS002G023082F01LogY ^ 2) 6 0 = q11EdgeS002G023082F01LogH6 := by
  have hBridge1 : q11EdgeS002G023082F01LogY = N3.frac (-28608551211) (1070903076565) := rfl
  have hInt2 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28608551211 : Int) * (-28608551211 : Int) * (1146833399396382252199225 : Int) = (818449202392409566521 : Int) * 1070903076565 * 1070903076565 := rfl
  have hBridge6 : (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) = N3.frac (818449202392409566521) (1146833399396382252199225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F01LogY ^ 2) = (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) := pow_two q11EdgeS002G023082F01LogY
  have hBridge8 : (q11EdgeS002G023082F01LogY ^ 2) = N3.frac (818449202392409566521) (1146833399396382252199225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G023082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G023082F01LogH5_exact : hsum (q11EdgeS002G023082F01LogY ^ 2) 5 1 = q11EdgeS002G023082F01LogH5 := by
  have hBridge1 : q11EdgeS002G023082F01LogY = N3.frac (-28608551211) (1070903076565) := rfl
  have hInt2 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28608551211 : Int) * (-28608551211 : Int) * (1146833399396382252199225 : Int) = (818449202392409566521 : Int) * 1070903076565 * 1070903076565 := rfl
  have hBridge6 : (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) = N3.frac (818449202392409566521) (1146833399396382252199225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F01LogY ^ 2) = (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) := pow_two q11EdgeS002G023082F01LogY
  have hBridge8 : (q11EdgeS002G023082F01LogY ^ 2) = N3.frac (818449202392409566521) (1146833399396382252199225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (818449202392409566521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1146833399396382252199225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G023082F01LogY ^ 2) * q11EdgeS002G023082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082F01LogY ^ 2) * q11EdgeS002G023082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082F01LogY ^ 2) * q11EdgeS002G023082F01LogH6)) = q11EdgeS002G023082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F01LogY ^ 2) 5 0 q11EdgeS002G023082F01LogH6 q11EdgeS002G023082F01LogH5 q11EdgeS002G023082F01LogH6_exact hBridge32
theorem q11EdgeS002G023082F01LogH4_exact : hsum (q11EdgeS002G023082F01LogY ^ 2) 4 2 = q11EdgeS002G023082F01LogH4 := by
  have hBridge1 : q11EdgeS002G023082F01LogY = N3.frac (-28608551211) (1070903076565) := rfl
  have hInt2 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28608551211 : Int) * (-28608551211 : Int) * (1146833399396382252199225 : Int) = (818449202392409566521 : Int) * 1070903076565 * 1070903076565 := rfl
  have hBridge6 : (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) = N3.frac (818449202392409566521) (1146833399396382252199225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F01LogY ^ 2) = (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) := pow_two q11EdgeS002G023082F01LogY
  have hBridge8 : (q11EdgeS002G023082F01LogY ^ 2) = N3.frac (818449202392409566521) (1146833399396382252199225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F01LogH4 = N3.frac (12622533436181736460290164) (113536506540241842967723275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12615167393360204774191475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (818449202392409566521 : Int) * (1 : Int) * (12615167393360204774191475 : Int) = (818449202392409566521 : Int) * 1146833399396382252199225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G023082F01LogY ^ 2) * q11EdgeS002G023082F01LogH5) = N3.frac (818449202392409566521) (12615167393360204774191475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12615167393360204774191475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113536506540241842967723275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12615167393360204774191475 + (818449202392409566521 : Int) * 9) * (113536506540241842967723275 : Int) = (12622533436181736460290164 : Int) * 9 * 12615167393360204774191475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082F01LogY ^ 2) * q11EdgeS002G023082F01LogH5)) = N3.frac (12622533436181736460290164) (113536506540241842967723275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113536506540241842967723275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113536506540241842967723275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12622533436181736460290164 : Int) * 113536506540241842967723275 = (12622533436181736460290164 : Int) * 113536506540241842967723275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082F01LogY ^ 2) * q11EdgeS002G023082F01LogH5)) = q11EdgeS002G023082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F01LogY ^ 2) 4 1 q11EdgeS002G023082F01LogH5 q11EdgeS002G023082F01LogH4 q11EdgeS002G023082F01LogH5_exact hBridge32
theorem q11EdgeS002G023082F01LogH3_exact : hsum (q11EdgeS002G023082F01LogY ^ 2) 3 3 = q11EdgeS002G023082F01LogH3 := by
  have hBridge1 : q11EdgeS002G023082F01LogY = N3.frac (-28608551211) (1070903076565) := rfl
  have hInt2 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28608551211 : Int) * (-28608551211 : Int) * (1146833399396382252199225 : Int) = (818449202392409566521 : Int) * 1070903076565 * 1070903076565 := rfl
  have hBridge6 : (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) = N3.frac (818449202392409566521) (1146833399396382252199225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F01LogY ^ 2) = (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) := pow_two q11EdgeS002G023082F01LogY
  have hBridge8 : (q11EdgeS002G023082F01LogY ^ 2) = N3.frac (818449202392409566521) (1146833399396382252199225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F01LogH3 = N3.frac (2067932921715813340682545166158253679172314435841) (14467495305681682135772381290590880135839996606875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F01LogH4 = N3.frac (12622533436181736460290164) (113536506540241842967723275) := rfl
  have hInt19 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113536506540241842967723275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14467495305681682135772381290590880135839996606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (818449202392409566521 : Int) * (12622533436181736460290164 : Int) * (14467495305681682135772381290590880135839996606875 : Int) = (1147878047001607000776410359556516909457777716 : Int) * 1146833399396382252199225 * 113536506540241842967723275 := rfl
  have hBridge23 : ((q11EdgeS002G023082F01LogY ^ 2) * q11EdgeS002G023082F01LogH4) = N3.frac (1147878047001607000776410359556516909457777716) (14467495305681682135772381290590880135839996606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14467495305681682135772381290590880135839996606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14467495305681682135772381290590880135839996606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14467495305681682135772381290590880135839996606875 + (1147878047001607000776410359556516909457777716 : Int) * 7) * (14467495305681682135772381290590880135839996606875 : Int) = (2067932921715813340682545166158253679172314435841 : Int) * 7 * 14467495305681682135772381290590880135839996606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082F01LogY ^ 2) * q11EdgeS002G023082F01LogH4)) = N3.frac (2067932921715813340682545166158253679172314435841) (14467495305681682135772381290590880135839996606875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14467495305681682135772381290590880135839996606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14467495305681682135772381290590880135839996606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2067932921715813340682545166158253679172314435841 : Int) * 14467495305681682135772381290590880135839996606875 = (2067932921715813340682545166158253679172314435841 : Int) * 14467495305681682135772381290590880135839996606875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082F01LogY ^ 2) * q11EdgeS002G023082F01LogH4)) = q11EdgeS002G023082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F01LogY ^ 2) 3 2 q11EdgeS002G023082F01LogH4 q11EdgeS002G023082F01LogH3 q11EdgeS002G023082F01LogH4_exact hBridge32
theorem q11EdgeS002G023082F01LogH2_exact : hsum (q11EdgeS002G023082F01LogY ^ 2) 2 4 = q11EdgeS002G023082F01LogH2 := by
  have hBridge1 : q11EdgeS002G023082F01LogY = N3.frac (-28608551211) (1070903076565) := rfl
  have hInt2 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28608551211 : Int) * (-28608551211 : Int) * (1146833399396382252199225 : Int) = (818449202392409566521 : Int) * 1070903076565 * 1070903076565 := rfl
  have hBridge6 : (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) = N3.frac (818449202392409566521) (1146833399396382252199225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F01LogY ^ 2) = (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) := pow_two q11EdgeS002G023082F01LogY
  have hBridge8 : (q11EdgeS002G023082F01LogY ^ 2) = N3.frac (818449202392409566521) (1146833399396382252199225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F01LogH2 = N3.frac (3320053862483604494311515558209620399263014743082680483941353578777013536) (16591806822166125908753239838212405163453297170335214879893194506504671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F01LogH3 = N3.frac (2067932921715813340682545166158253679172314435841) (14467495305681682135772381290590880135839996606875) := rfl
  have hInt19 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14467495305681682135772381290590880135839996606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16591806822166125908753239838212405163453297170335214879893194506504671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (818449202392409566521 : Int) * (2067932921715813340682545166158253679172314435841 : Int) * (16591806822166125908753239838212405163453297170335214879893194506504671875 : Int) = (1692498050379312560867590567139366572355309015637507962714677476079161 : Int) * 1146833399396382252199225 * 14467495305681682135772381290590880135839996606875 := rfl
  have hBridge23 : ((q11EdgeS002G023082F01LogY ^ 2) * q11EdgeS002G023082F01LogH3) = N3.frac (1692498050379312560867590567139366572355309015637507962714677476079161) (16591806822166125908753239838212405163453297170335214879893194506504671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16591806822166125908753239838212405163453297170335214879893194506504671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16591806822166125908753239838212405163453297170335214879893194506504671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16591806822166125908753239838212405163453297170335214879893194506504671875 + (1692498050379312560867590567139366572355309015637507962714677476079161 : Int) * 5) * (16591806822166125908753239838212405163453297170335214879893194506504671875 : Int) = (3320053862483604494311515558209620399263014743082680483941353578777013536 : Int) * 5 * 16591806822166125908753239838212405163453297170335214879893194506504671875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082F01LogY ^ 2) * q11EdgeS002G023082F01LogH3)) = N3.frac (3320053862483604494311515558209620399263014743082680483941353578777013536) (16591806822166125908753239838212405163453297170335214879893194506504671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16591806822166125908753239838212405163453297170335214879893194506504671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16591806822166125908753239838212405163453297170335214879893194506504671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3320053862483604494311515558209620399263014743082680483941353578777013536 : Int) * 16591806822166125908753239838212405163453297170335214879893194506504671875 = (3320053862483604494311515558209620399263014743082680483941353578777013536 : Int) * 16591806822166125908753239838212405163453297170335214879893194506504671875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082F01LogY ^ 2) * q11EdgeS002G023082F01LogH3)) = q11EdgeS002G023082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F01LogY ^ 2) 2 3 q11EdgeS002G023082F01LogH3 q11EdgeS002G023082F01LogH2 q11EdgeS002G023082F01LogH3_exact hBridge32
theorem q11EdgeS002G023082F01LogH1_exact : hsum (q11EdgeS002G023082F01LogY ^ 2) 1 5 = q11EdgeS002G023082F01LogH1 := by
  have hBridge1 : q11EdgeS002G023082F01LogY = N3.frac (-28608551211) (1070903076565) := rfl
  have hInt2 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28608551211 : Int) * (-28608551211 : Int) * (1146833399396382252199225 : Int) = (818449202392409566521 : Int) * 1070903076565 * 1070903076565 := rfl
  have hBridge6 : (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) = N3.frac (818449202392409566521) (1146833399396382252199225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F01LogY ^ 2) = (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) := pow_two q11EdgeS002G023082F01LogY
  have hBridge8 : (q11EdgeS002G023082F01LogY ^ 2) = N3.frac (818449202392409566521) (1146833399396382252199225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F01LogH1 = N3.frac (19036190106299813109022486425188873763891514352271479938270882655068835789966774121428897882581643) (57084114659978593424466351347677634553319225174219586693984916631856662794585075860675867262890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F01LogH2 = N3.frac (3320053862483604494311515558209620399263014743082680483941353578777013536) (16591806822166125908753239838212405163453297170335214879893194506504671875) := rfl
  have hInt19 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16591806822166125908753239838212405163453297170335214879893194506504671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19028038219992864474822117115892544851106408391406528897994972210618887598195025286891955754296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (818449202392409566521 : Int) * (3320053862483604494311515558209620399263014743082680483941353578777013536 : Int) * (19028038219992864474822117115892544851106408391406528897994972210618887598195025286891955754296875 : Int) = (2717295435649544733456436432109637595035320288317013425303481483316063923916278178980709428256 : Int) * 1146833399396382252199225 * 16591806822166125908753239838212405163453297170335214879893194506504671875 := rfl
  have hBridge23 : ((q11EdgeS002G023082F01LogY ^ 2) * q11EdgeS002G023082F01LogH2) = N3.frac (2717295435649544733456436432109637595035320288317013425303481483316063923916278178980709428256) (19028038219992864474822117115892544851106408391406528897994972210618887598195025286891955754296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19028038219992864474822117115892544851106408391406528897994972210618887598195025286891955754296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57084114659978593424466351347677634553319225174219586693984916631856662794585075860675867262890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19028038219992864474822117115892544851106408391406528897994972210618887598195025286891955754296875 + (2717295435649544733456436432109637595035320288317013425303481483316063923916278178980709428256 : Int) * 3) * (57084114659978593424466351347677634553319225174219586693984916631856662794585075860675867262890625 : Int) = (19036190106299813109022486425188873763891514352271479938270882655068835789966774121428897882581643 : Int) * 3 * 19028038219992864474822117115892544851106408391406528897994972210618887598195025286891955754296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082F01LogY ^ 2) * q11EdgeS002G023082F01LogH2)) = N3.frac (19036190106299813109022486425188873763891514352271479938270882655068835789966774121428897882581643) (57084114659978593424466351347677634553319225174219586693984916631856662794585075860675867262890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57084114659978593424466351347677634553319225174219586693984916631856662794585075860675867262890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57084114659978593424466351347677634553319225174219586693984916631856662794585075860675867262890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19036190106299813109022486425188873763891514352271479938270882655068835789966774121428897882581643 : Int) * 57084114659978593424466351347677634553319225174219586693984916631856662794585075860675867262890625 = (19036190106299813109022486425188873763891514352271479938270882655068835789966774121428897882581643 : Int) * 57084114659978593424466351347677634553319225174219586693984916631856662794585075860675867262890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082F01LogY ^ 2) * q11EdgeS002G023082F01LogH2)) = q11EdgeS002G023082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F01LogY ^ 2) 1 4 q11EdgeS002G023082F01LogH2 q11EdgeS002G023082F01LogH1 q11EdgeS002G023082F01LogH2_exact hBridge32
theorem q11EdgeS002G023082F01LogH0_exact : hsum (q11EdgeS002G023082F01LogY ^ 2) 0 6 = q11EdgeS002G023082F01LogH0 := by
  have hBridge1 : q11EdgeS002G023082F01LogY = N3.frac (-28608551211) (1070903076565) := rfl
  have hInt2 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28608551211 : Int) * (-28608551211 : Int) * (1146833399396382252199225 : Int) = (818449202392409566521 : Int) * 1070903076565 * 1070903076565 := rfl
  have hBridge6 : (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) = N3.frac (818449202392409566521) (1146833399396382252199225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F01LogY ^ 2) = (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) := pow_two q11EdgeS002G023082F01LogY
  have hBridge8 : (q11EdgeS002G023082F01LogY ^ 2) = N3.frac (818449202392409566521) (1146833399396382252199225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F01LogH0 = N3.frac (21827183140548400286086853468430032801703808019766936690822350487317282098665301421659199811958717783297870715307635579876) (21821989755678703165980302451233990637155979446705127024658389849082893847062528433225214903623477426681728874212294921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F01LogH1 = N3.frac (19036190106299813109022486425188873763891514352271479938270882655068835789966774121428897882581643) (57084114659978593424466351347677634553319225174219586693984916631856662794585075860675867262890625) := rfl
  have hInt19 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57084114659978593424466351347677634553319225174219586693984916631856662794585075860675867262890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21821989755678703165980302451233990637155979446705127024658389849082893847062528433225214903623477426681728874212294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (818449202392409566521 : Int) * (19036190106299813109022486425188873763891514352271479938270882655068835789966774121428897882581643 : Int) * (21821989755678703165980302451233990637155979446705127024658389849082893847062528433225214903623477426681728874212294921875 : Int) = (5193384869697120106551017196042164547828573061809666163960638234388251602772988433984908335240356616141841095340658001 : Int) * 1146833399396382252199225 * 57084114659978593424466351347677634553319225174219586693984916631856662794585075860675867262890625 := rfl
  have hBridge23 : ((q11EdgeS002G023082F01LogY ^ 2) * q11EdgeS002G023082F01LogH1) = N3.frac (5193384869697120106551017196042164547828573061809666163960638234388251602772988433984908335240356616141841095340658001) (21821989755678703165980302451233990637155979446705127024658389849082893847062528433225214903623477426681728874212294921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21821989755678703165980302451233990637155979446705127024658389849082893847062528433225214903623477426681728874212294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21821989755678703165980302451233990637155979446705127024658389849082893847062528433225214903623477426681728874212294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21821989755678703165980302451233990637155979446705127024658389849082893847062528433225214903623477426681728874212294921875 + (5193384869697120106551017196042164547828573061809666163960638234388251602772988433984908335240356616141841095340658001 : Int) * 1) * (21821989755678703165980302451233990637155979446705127024658389849082893847062528433225214903623477426681728874212294921875 : Int) = (21827183140548400286086853468430032801703808019766936690822350487317282098665301421659199811958717783297870715307635579876 : Int) * 1 * 21821989755678703165980302451233990637155979446705127024658389849082893847062528433225214903623477426681728874212294921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082F01LogY ^ 2) * q11EdgeS002G023082F01LogH1)) = N3.frac (21827183140548400286086853468430032801703808019766936690822350487317282098665301421659199811958717783297870715307635579876) (21821989755678703165980302451233990637155979446705127024658389849082893847062528433225214903623477426681728874212294921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21821989755678703165980302451233990637155979446705127024658389849082893847062528433225214903623477426681728874212294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21821989755678703165980302451233990637155979446705127024658389849082893847062528433225214903623477426681728874212294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21827183140548400286086853468430032801703808019766936690822350487317282098665301421659199811958717783297870715307635579876 : Int) * 21821989755678703165980302451233990637155979446705127024658389849082893847062528433225214903623477426681728874212294921875 = (21827183140548400286086853468430032801703808019766936690822350487317282098665301421659199811958717783297870715307635579876 : Int) * 21821989755678703165980302451233990637155979446705127024658389849082893847062528433225214903623477426681728874212294921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082F01LogY ^ 2) * q11EdgeS002G023082F01LogH1)) = q11EdgeS002G023082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F01LogY ^ 2) 0 5 q11EdgeS002G023082F01LogH1 q11EdgeS002G023082F01LogH0 q11EdgeS002G023082F01LogH1_exact hBridge32
theorem q11EdgeS002G023082F01LogP0_exact : (q11EdgeS002G023082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G023082F01LogP0 := by
  have hBridge1 : q11EdgeS002G023082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G023082F01LogP1_exact : (q11EdgeS002G023082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G023082F01LogP1 := by
  have hBridge1 : q11EdgeS002G023082F01LogP1 = N3.frac (818449202392409566521) (1146833399396382252199225) := rfl
  have hBridge2 : q11EdgeS002G023082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082F01LogY = N3.frac (-28608551211) (1070903076565) := rfl
  have hInt4 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28608551211 : Int) * (-28608551211 : Int) * (1146833399396382252199225 : Int) = (818449202392409566521 : Int) * 1070903076565 * 1070903076565 := rfl
  have hBridge8 : (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) = N3.frac (818449202392409566521) (1146833399396382252199225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F01LogY ^ 2) = (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) := pow_two q11EdgeS002G023082F01LogY
  have hBridge10 : (q11EdgeS002G023082F01LogY ^ 2) = N3.frac (818449202392409566521) (1146833399396382252199225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (818449202392409566521 : Int) * (1146833399396382252199225 : Int) = (818449202392409566521 : Int) * 1 * 1146833399396382252199225 := rfl
  have hBridge15 : (q11EdgeS002G023082F01LogP0 * (q11EdgeS002G023082F01LogY ^ 2)) = N3.frac (818449202392409566521) (1146833399396382252199225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (818449202392409566521 : Int) * 1146833399396382252199225 = (818449202392409566521 : Int) * 1146833399396382252199225 := rfl
  have hBridge19 : (q11EdgeS002G023082F01LogP0 * (q11EdgeS002G023082F01LogY ^ 2)) = q11EdgeS002G023082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F01LogY ^ 2) 0 q11EdgeS002G023082F01LogP0 q11EdgeS002G023082F01LogP1 q11EdgeS002G023082F01LogP0_exact hBridge19
theorem q11EdgeS002G023082F01LogP2_exact : (q11EdgeS002G023082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G023082F01LogP2 := by
  have hBridge1 : q11EdgeS002G023082F01LogP2 = N3.frac (669859096896771397306542000381199124043441) (1315226845971062012342943753690080012349090600625) := rfl
  have hBridge2 : q11EdgeS002G023082F01LogP1 = N3.frac (818449202392409566521) (1146833399396382252199225) := rfl
  have hBridge3 : q11EdgeS002G023082F01LogY = N3.frac (-28608551211) (1070903076565) := rfl
  have hInt4 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28608551211 : Int) * (-28608551211 : Int) * (1146833399396382252199225 : Int) = (818449202392409566521 : Int) * 1070903076565 * 1070903076565 := rfl
  have hBridge8 : (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) = N3.frac (818449202392409566521) (1146833399396382252199225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F01LogY ^ 2) = (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) := pow_two q11EdgeS002G023082F01LogY
  have hBridge10 : (q11EdgeS002G023082F01LogY ^ 2) = N3.frac (818449202392409566521) (1146833399396382252199225) := hBridge9.trans hBridge8
  have hInt11 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1315226845971062012342943753690080012349090600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (818449202392409566521 : Int) * (818449202392409566521 : Int) * (1315226845971062012342943753690080012349090600625 : Int) = (669859096896771397306542000381199124043441 : Int) * 1146833399396382252199225 * 1146833399396382252199225 := rfl
  have hBridge15 : (q11EdgeS002G023082F01LogP1 * (q11EdgeS002G023082F01LogY ^ 2)) = N3.frac (669859096896771397306542000381199124043441) (1315226845971062012342943753690080012349090600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1315226845971062012342943753690080012349090600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1315226845971062012342943753690080012349090600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (669859096896771397306542000381199124043441 : Int) * 1315226845971062012342943753690080012349090600625 = (669859096896771397306542000381199124043441 : Int) * 1315226845971062012342943753690080012349090600625 := rfl
  have hBridge19 : (q11EdgeS002G023082F01LogP1 * (q11EdgeS002G023082F01LogY ^ 2)) = q11EdgeS002G023082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F01LogY ^ 2) 1 q11EdgeS002G023082F01LogP1 q11EdgeS002G023082F01LogP2 q11EdgeS002G023082F01LogP1_exact hBridge19
theorem q11EdgeS002G023082F01LogP3_exact : (q11EdgeS002G023082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G023082F01LogP3 := by
  have hBridge1 : q11EdgeS002G023082F01LogP3 = N3.frac (548245643570462344345374849892967732203519864808153591583238761) (1508346074742375082613930894382945923950299742757746807263017682409515625) := rfl
  have hBridge2 : q11EdgeS002G023082F01LogP2 = N3.frac (669859096896771397306542000381199124043441) (1315226845971062012342943753690080012349090600625) := rfl
  have hBridge3 : q11EdgeS002G023082F01LogY = N3.frac (-28608551211) (1070903076565) := rfl
  have hInt4 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28608551211 : Int) * (-28608551211 : Int) * (1146833399396382252199225 : Int) = (818449202392409566521 : Int) * 1070903076565 * 1070903076565 := rfl
  have hBridge8 : (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) = N3.frac (818449202392409566521) (1146833399396382252199225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F01LogY ^ 2) = (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) := pow_two q11EdgeS002G023082F01LogY
  have hBridge10 : (q11EdgeS002G023082F01LogY ^ 2) = N3.frac (818449202392409566521) (1146833399396382252199225) := hBridge9.trans hBridge8
  have hInt11 : (1315226845971062012342943753690080012349090600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1508346074742375082613930894382945923950299742757746807263017682409515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (669859096896771397306542000381199124043441 : Int) * (818449202392409566521 : Int) * (1508346074742375082613930894382945923950299742757746807263017682409515625 : Int) = (548245643570462344345374849892967732203519864808153591583238761 : Int) * 1315226845971062012342943753690080012349090600625 * 1146833399396382252199225 := rfl
  have hBridge15 : (q11EdgeS002G023082F01LogP2 * (q11EdgeS002G023082F01LogY ^ 2)) = N3.frac (548245643570462344345374849892967732203519864808153591583238761) (1508346074742375082613930894382945923950299742757746807263017682409515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1508346074742375082613930894382945923950299742757746807263017682409515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1508346074742375082613930894382945923950299742757746807263017682409515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (548245643570462344345374849892967732203519864808153591583238761 : Int) * 1508346074742375082613930894382945923950299742757746807263017682409515625 = (548245643570462344345374849892967732203519864808153591583238761 : Int) * 1508346074742375082613930894382945923950299742757746807263017682409515625 := rfl
  have hBridge19 : (q11EdgeS002G023082F01LogP2 * (q11EdgeS002G023082F01LogY ^ 2)) = q11EdgeS002G023082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F01LogY ^ 2) 2 q11EdgeS002G023082F01LogP2 q11EdgeS002G023082F01LogP3 q11EdgeS002G023082F01LogP2_exact hBridge19
theorem q11EdgeS002G023082F01LogP4_exact : (q11EdgeS002G023082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G023082F01LogP4 := by
  have hBridge1 : q11EdgeS002G023082F01LogP4 = N3.frac (448711209695358171841033057549891206191475445983604832424515754215486718293255120481) (1729821656362987679529283374172049531918764399218775354363179291874444327108638662444723250390625) := rfl
  have hBridge2 : q11EdgeS002G023082F01LogP3 = N3.frac (548245643570462344345374849892967732203519864808153591583238761) (1508346074742375082613930894382945923950299742757746807263017682409515625) := rfl
  have hBridge3 : q11EdgeS002G023082F01LogY = N3.frac (-28608551211) (1070903076565) := rfl
  have hInt4 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28608551211 : Int) * (-28608551211 : Int) * (1146833399396382252199225 : Int) = (818449202392409566521 : Int) * 1070903076565 * 1070903076565 := rfl
  have hBridge8 : (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) = N3.frac (818449202392409566521) (1146833399396382252199225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F01LogY ^ 2) = (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) := pow_two q11EdgeS002G023082F01LogY
  have hBridge10 : (q11EdgeS002G023082F01LogY ^ 2) = N3.frac (818449202392409566521) (1146833399396382252199225) := hBridge9.trans hBridge8
  have hInt11 : (1508346074742375082613930894382945923950299742757746807263017682409515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1729821656362987679529283374172049531918764399218775354363179291874444327108638662444723250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (548245643570462344345374849892967732203519864808153591583238761 : Int) * (818449202392409566521 : Int) * (1729821656362987679529283374172049531918764399218775354363179291874444327108638662444723250390625 : Int) = (448711209695358171841033057549891206191475445983604832424515754215486718293255120481 : Int) * 1508346074742375082613930894382945923950299742757746807263017682409515625 * 1146833399396382252199225 := rfl
  have hBridge15 : (q11EdgeS002G023082F01LogP3 * (q11EdgeS002G023082F01LogY ^ 2)) = N3.frac (448711209695358171841033057549891206191475445983604832424515754215486718293255120481) (1729821656362987679529283374172049531918764399218775354363179291874444327108638662444723250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1729821656362987679529283374172049531918764399218775354363179291874444327108638662444723250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1729821656362987679529283374172049531918764399218775354363179291874444327108638662444723250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (448711209695358171841033057549891206191475445983604832424515754215486718293255120481 : Int) * 1729821656362987679529283374172049531918764399218775354363179291874444327108638662444723250390625 = (448711209695358171841033057549891206191475445983604832424515754215486718293255120481 : Int) * 1729821656362987679529283374172049531918764399218775354363179291874444327108638662444723250390625 := rfl
  have hBridge19 : (q11EdgeS002G023082F01LogP3 * (q11EdgeS002G023082F01LogY ^ 2)) = q11EdgeS002G023082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F01LogY ^ 2) 3 q11EdgeS002G023082F01LogP3 q11EdgeS002G023082F01LogP4 q11EdgeS002G023082F01LogP3_exact hBridge19
theorem q11EdgeS002G023082F01LogP5_exact : (q11EdgeS002G023082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G023082F01LogP5 := by
  have hBridge1 : q11EdgeS002G023082F01LogP5 = N3.frac (367247331679699130137141409485303343528214592520182191265030167038758313193747976890577388948012839016601) (1983817250516245742361845677384908239741452676973193365878035440825717622460229857565928627602134311516520806746572265625) := rfl
  have hBridge2 : q11EdgeS002G023082F01LogP4 = N3.frac (448711209695358171841033057549891206191475445983604832424515754215486718293255120481) (1729821656362987679529283374172049531918764399218775354363179291874444327108638662444723250390625) := rfl
  have hBridge3 : q11EdgeS002G023082F01LogY = N3.frac (-28608551211) (1070903076565) := rfl
  have hInt4 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28608551211 : Int) * (-28608551211 : Int) * (1146833399396382252199225 : Int) = (818449202392409566521 : Int) * 1070903076565 * 1070903076565 := rfl
  have hBridge8 : (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) = N3.frac (818449202392409566521) (1146833399396382252199225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F01LogY ^ 2) = (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) := pow_two q11EdgeS002G023082F01LogY
  have hBridge10 : (q11EdgeS002G023082F01LogY ^ 2) = N3.frac (818449202392409566521) (1146833399396382252199225) := hBridge9.trans hBridge8
  have hInt11 : (1729821656362987679529283374172049531918764399218775354363179291874444327108638662444723250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1983817250516245742361845677384908239741452676973193365878035440825717622460229857565928627602134311516520806746572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (448711209695358171841033057549891206191475445983604832424515754215486718293255120481 : Int) * (818449202392409566521 : Int) * (1983817250516245742361845677384908239741452676973193365878035440825717622460229857565928627602134311516520806746572265625 : Int) = (367247331679699130137141409485303343528214592520182191265030167038758313193747976890577388948012839016601 : Int) * 1729821656362987679529283374172049531918764399218775354363179291874444327108638662444723250390625 * 1146833399396382252199225 := rfl
  have hBridge15 : (q11EdgeS002G023082F01LogP4 * (q11EdgeS002G023082F01LogY ^ 2)) = N3.frac (367247331679699130137141409485303343528214592520182191265030167038758313193747976890577388948012839016601) (1983817250516245742361845677384908239741452676973193365878035440825717622460229857565928627602134311516520806746572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1983817250516245742361845677384908239741452676973193365878035440825717622460229857565928627602134311516520806746572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1983817250516245742361845677384908239741452676973193365878035440825717622460229857565928627602134311516520806746572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (367247331679699130137141409485303343528214592520182191265030167038758313193747976890577388948012839016601 : Int) * 1983817250516245742361845677384908239741452676973193365878035440825717622460229857565928627602134311516520806746572265625 = (367247331679699130137141409485303343528214592520182191265030167038758313193747976890577388948012839016601 : Int) * 1983817250516245742361845677384908239741452676973193365878035440825717622460229857565928627602134311516520806746572265625 := rfl
  have hBridge19 : (q11EdgeS002G023082F01LogP4 * (q11EdgeS002G023082F01LogY ^ 2)) = q11EdgeS002G023082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F01LogY ^ 2) 4 q11EdgeS002G023082F01LogP4 q11EdgeS002G023082F01LogP5 q11EdgeS002G023082F01LogP4_exact hBridge19
theorem q11EdgeS002G023082F01LogP6_exact : (q11EdgeS002G023082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G023082F01LogP6 := by
  have hBridge1 : q11EdgeS002G023082F01LogP6 = N3.frac (300573285693990438891262183627218180016805940486996922319386653337052844977956474961651304002696926225385287565248954332815121) (2275107881190730559143417407785690994386131158689897633586711843612801201267626451278995079298622233384791890694816863780791575028265547119140625) := rfl
  have hBridge2 : q11EdgeS002G023082F01LogP5 = N3.frac (367247331679699130137141409485303343528214592520182191265030167038758313193747976890577388948012839016601) (1983817250516245742361845677384908239741452676973193365878035440825717622460229857565928627602134311516520806746572265625) := rfl
  have hBridge3 : q11EdgeS002G023082F01LogY = N3.frac (-28608551211) (1070903076565) := rfl
  have hInt4 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28608551211 : Int) * (-28608551211 : Int) * (1146833399396382252199225 : Int) = (818449202392409566521 : Int) * 1070903076565 * 1070903076565 := rfl
  have hBridge8 : (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) = N3.frac (818449202392409566521) (1146833399396382252199225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F01LogY ^ 2) = (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) := pow_two q11EdgeS002G023082F01LogY
  have hBridge10 : (q11EdgeS002G023082F01LogY ^ 2) = N3.frac (818449202392409566521) (1146833399396382252199225) := hBridge9.trans hBridge8
  have hInt11 : (1983817250516245742361845677384908239741452676973193365878035440825717622460229857565928627602134311516520806746572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2275107881190730559143417407785690994386131158689897633586711843612801201267626451278995079298622233384791890694816863780791575028265547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (367247331679699130137141409485303343528214592520182191265030167038758313193747976890577388948012839016601 : Int) * (818449202392409566521 : Int) * (2275107881190730559143417407785690994386131158689897633586711843612801201267626451278995079298622233384791890694816863780791575028265547119140625 : Int) = (300573285693990438891262183627218180016805940486996922319386653337052844977956474961651304002696926225385287565248954332815121 : Int) * 1983817250516245742361845677384908239741452676973193365878035440825717622460229857565928627602134311516520806746572265625 * 1146833399396382252199225 := rfl
  have hBridge15 : (q11EdgeS002G023082F01LogP5 * (q11EdgeS002G023082F01LogY ^ 2)) = N3.frac (300573285693990438891262183627218180016805940486996922319386653337052844977956474961651304002696926225385287565248954332815121) (2275107881190730559143417407785690994386131158689897633586711843612801201267626451278995079298622233384791890694816863780791575028265547119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2275107881190730559143417407785690994386131158689897633586711843612801201267626451278995079298622233384791890694816863780791575028265547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2275107881190730559143417407785690994386131158689897633586711843612801201267626451278995079298622233384791890694816863780791575028265547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (300573285693990438891262183627218180016805940486996922319386653337052844977956474961651304002696926225385287565248954332815121 : Int) * 2275107881190730559143417407785690994386131158689897633586711843612801201267626451278995079298622233384791890694816863780791575028265547119140625 = (300573285693990438891262183627218180016805940486996922319386653337052844977956474961651304002696926225385287565248954332815121 : Int) * 2275107881190730559143417407785690994386131158689897633586711843612801201267626451278995079298622233384791890694816863780791575028265547119140625 := rfl
  have hBridge19 : (q11EdgeS002G023082F01LogP5 * (q11EdgeS002G023082F01LogY ^ 2)) = q11EdgeS002G023082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F01LogY ^ 2) 5 q11EdgeS002G023082F01LogP5 q11EdgeS002G023082F01LogP6 q11EdgeS002G023082F01LogP5_exact hBridge19
def q11EdgeS002G023082F01LogPositive : QI := ⟨((1494866967203 : Rat) / 549755813888), ((373716741801 : Rat) / 137438953472)⟩
theorem q11EdgeS002G023082F01LogPositive_exact : logPos q11EdgeS002G023082F01LogArgument q11EdgeS002G023082F01LogK = q11EdgeS002G023082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G023082F01LogArgument q11EdgeS002G023082F01LogK q11EdgeS002G023082F01LogDown q11EdgeS002G023082F01LogUp q11EdgeS002G023082F01LogY q11EdgeS002G023082F01LogH0 q11EdgeS002G023082F01LogP6 q11EdgeS002G023082F01LogPositive
    q11EdgeS002G023082F01LogDown_exact q11EdgeS002G023082F01LogUp_exact q11EdgeS002G023082F01LogY_exact q11EdgeS002G023082F01LogH0_exact q11EdgeS002G023082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F01LogDown = N3.frac (521147262677) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G023082F01LogUp = N3.frac (1042294525355) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G023082F01LogY = N3.frac (-28608551211) (1070903076565) := rfl
  have hBridge7 : q11EdgeS002G023082F01LogH0 = N3.frac (21827183140548400286086853468430032801703808019766936690822350487317282098665301421659199811958717783297870715307635579876) (21821989755678703165980302451233990637155979446705127024658389849082893847062528433225214903623477426681728874212294921875) := rfl
  have hBridge8 : q11EdgeS002G023082F01LogP6 = N3.frac (300573285693990438891262183627218180016805940486996922319386653337052844977956474961651304002696926225385287565248954332815121) (2275107881190730559143417407785690994386131158689897633586711843612801201267626451278995079298622233384791890694816863780791575028265547119140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (521147262677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 521147262676 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G023082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1070903076565 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070903076564 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-28608551211 : Int) * 1 < (0 : Int) * 1070903076565 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28608551210 rfl
  have hBridge16 : q11EdgeS002G023082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G023082F01LogY) = N3.frac (28608551211) (1070903076565) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-28608551211) (1070903076565))
  have hInt18 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (21821989755678703165980302451233990637155979446705127024658389849082893847062528433225214903623477426681728874212294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23369235966126235900097711739215691454032742991262426983065794307522037064532570287068671805823671942597292670467140522785063818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-28608551211 : Int) * (21827183140548400286086853468430032801703808019766936690822350487317282098665301421659199811958717783297870715307635579876 : Int) * (23369235966126235900097711739215691454032742991262426983065794307522037064532570287068671805823671942597292670467140522785063818359375 : Int) = (-624444086668254720208642798245433565177953199787214908603986087619807270924999830470288322409702547921373534826135694106208227029836 : Int) * 1070903076565 * 21821989755678703165980302451233990637155979446705127024658389849082893847062528433225214903623477426681728874212294921875 := rfl
  have hBridge22 : (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogH0) = N3.frac (-624444086668254720208642798245433565177953199787214908603986087619807270924999830470288322409702547921373534826135694106208227029836) (23369235966126235900097711739215691454032742991262426983065794307522037064532570287068671805823671942597292670467140522785063818359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23369235966126235900097711739215691454032742991262426983065794307522037064532570287068671805823671942597292670467140522785063818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23369235966126235900097711739215691454032742991262426983065794307522037064532570287068671805823671942597292670467140522785063818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-624444086668254720208642798245433565177953199787214908603986087619807270924999830470288322409702547921373534826135694106208227029836 : Int) * (23369235966126235900097711739215691454032742991262426983065794307522037064532570287068671805823671942597292670467140522785063818359375 : Int) = (-1248888173336509440417285596490867130355906399574429817207972175239614541849999660940576644819405095842747069652271388212416454059672 : Int) * 1 * 23369235966126235900097711739215691454032742991262426983065794307522037064532570287068671805823671942597292670467140522785063818359375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogH0)) = N3.frac (-1248888173336509440417285596490867130355906399574429817207972175239614541849999660940576644819405095842747069652271388212416454059672) (23369235966126235900097711739215691454032742991262426983065794307522037064532570287068671805823671942597292670467140522785063818359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2275107881190730559143417407785690994386131158689897633586711843612801201267626451278995079298622233384791890694816863780791575028265547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2436420029484431851346648393065673670072522001408619610592922789027071951055228944609848909582390692097485089227342574922094215448801601245680667911376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28608551211 : Int) * (300573285693990438891262183627218180016805940486996922319386653337052844977956474961651304002696926225385287565248954332815121 : Int) * (2436420029484431851346648393065673670072522001408619610592922789027071951055228944609848909582390692097485089227342574922094215448801601245680667911376953125 : Int) = (8598966236435059145965040240726957036481009589071269731773561970102980359365111980069440591686084296031223927516386213994541726923661531 : Int) * 1070903076565 * 2275107881190730559143417407785690994386131158689897633586711843612801201267626451278995079298622233384791890694816863780791575028265547119140625 := rfl
  have hBridge32 : ((-q11EdgeS002G023082F01LogY) * q11EdgeS002G023082F01LogP6) = N3.frac (8598966236435059145965040240726957036481009589071269731773561970102980359365111980069440591686084296031223927516386213994541726923661531) (2436420029484431851346648393065673670072522001408619610592922789027071951055228944609848909582390692097485089227342574922094215448801601245680667911376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1070903076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-28608551211 : Int) * (-28608551211 : Int) * (1146833399396382252199225 : Int) = (818449202392409566521 : Int) * 1070903076565 * 1070903076565 := rfl
  have hBridge37 : (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) = N3.frac (818449202392409566521) (1146833399396382252199225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G023082F01LogY ^ 2) = (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogY) := pow_two q11EdgeS002G023082F01LogY
  have hBridge39 : (q11EdgeS002G023082F01LogY ^ 2) = N3.frac (818449202392409566521) (1146833399396382252199225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1146833399396382252199225 - (818449202392409566521 : Int) * 1) * (1146833399396382252199225 : Int) = (1146014950193989842632704 : Int) * 1 * 1146833399396382252199225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G023082F01LogY ^ 2)) = N3.frac (1146014950193989842632704) (1146833399396382252199225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2436420029484431851346648393065673670072522001408619610592922789027071951055228944609848909582390692097485089227342574922094215448801601245680667911376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1146833399396382252199225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2434681253799250394204912640087118229517834641348340692482794120233665876874800001283611783530707886162102268737900811854841353684185620915263897600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1146014950193989842632704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8598966236435059145965040240726957036481009589071269731773561970102980359365111980069440591686084296031223927516386213994541726923661531 : Int) * 1146833399396382252199225 * (2434681253799250394204912640087118229517834641348340692482794120233665876874800001283611783530707886162102268737900811854841353684185620915263897600000000000 : Int) = (8598966236435059145965040240726957036481009589071269731773561970102980359365111980069440591686084296031223927516386213994541726923661531 : Int) * 2436420029484431851346648393065673670072522001408619610592922789027071951055228944609848909582390692097485089227342574922094215448801601245680667911376953125 * (1146014950193989842632704 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G023082F01LogY) * q11EdgeS002G023082F01LogP6) / ((1 : Rat) - (q11EdgeS002G023082F01LogY ^ 2))) = N3.frac (8598966236435059145965040240726957036481009589071269731773561970102980359365111980069440591686084296031223927516386213994541726923661531) (2434681253799250394204912640087118229517834641348340692482794120233665876874800001283611783530707886162102268737900811854841353684185620915263897600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2434681253799250394204912640087118229517834641348340692482794120233665876874800001283611783530707886162102268737900811854841353684185620915263897600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1217340626899625197102456320043559114758917320674170346241397060116832938437400000641805891765353943081051134368950405927420676842092810457631948800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8598966236435059145965040240726957036481009589071269731773561970102980359365111980069440591686084296031223927516386213994541726923661531 : Int) * (1217340626899625197102456320043559114758917320674170346241397060116832938437400000641805891765353943081051134368950405927420676842092810457631948800000000000 : Int) = (8598966236435059145965040240726957036481009589071269731773561970102980359365111980069440591686084296031223927516386213994541726923661531 : Int) * 1 * 2434681253799250394204912640087118229517834641348340692482794120233665876874800001283611783530707886162102268737900811854841353684185620915263897600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G023082F01LogY) * q11EdgeS002G023082F01LogP6) / ((1 : Rat) - (q11EdgeS002G023082F01LogY ^ 2)))) = N3.frac (8598966236435059145965040240726957036481009589071269731773561970102980359365111980069440591686084296031223927516386213994541726923661531) (1217340626899625197102456320043559114758917320674170346241397060116832938437400000641805891765353943081051134368950405927420676842092810457631948800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G023082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G023082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G023082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G023082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1042294525355 : Int) * 549755813888 - (521147262677 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G023082F01LogUp - q11EdgeS002G023082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1042294525354 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (521147262677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1042294525354 : Int) = (1 : Int) * 1099511627776 * (521147262677 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G023082F01LogUp - q11EdgeS002G023082F01LogDown) / q11EdgeS002G023082F01LogDown) = N3.frac (1) (1042294525354) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (23369235966126235900097711739215691454032742991262426983065794307522037064532570287068671805823671942597292670467140522785063818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1217340626899625197102456320043559114758917320674170346241397060116832938437400000641805891765353943081051134368950405927420676842092810457631948800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2678149379179175433625403904095830052469618105483174761731073532257032464562280001411972961883778674778312495611690893040325489052604183006790287360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1248888173336509440417285596490867130355906399574429817207972175239614541849999660940576644819405095842747069652271388212416454059672 : Int) * 1217340626899625197102456320043559114758917320674170346241397060116832938437400000641805891765353943081051134368950405927420676842092810457631948800000000000 - (8598966236435059145965040240726957036481009589071269731773561970102980359365111980069440591686084296031223927516386213994541726923661531 : Int) * 23369235966126235900097711739215691454032742991262426983065794307522037064532570287068671805823671942597292670467140522785063818359375) * (2678149379179175433625403904095830052469618105483174761731073532257032464562280001411972961883778674778312495611690893040325489052604183006790287360000000000 : Int) = (-143124451776410281993491541120053308698461577511185654611362149308478947777840059655228636550248897369665180246763440950926652188145084757306468799351526677 : Int) * 23369235966126235900097711739215691454032742991262426983065794307522037064532570287068671805823671942597292670467140522785063818359375 * 1217340626899625197102456320043559114758917320674170346241397060116832938437400000641805891765353943081051134368950405927420676842092810457631948800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082F01LogY) * q11EdgeS002G023082F01LogP6) / ((1 : Rat) - (q11EdgeS002G023082F01LogY ^ 2))))) = N3.frac (-143124451776410281993491541120053308698461577511185654611362149308478947777840059655228636550248897369665180246763440950926652188145084757306468799351526677) (2678149379179175433625403904095830052469618105483174761731073532257032464562280001411972961883778674778312495611690893040325489052604183006790287360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G023082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2678149379179175433625403904095830052469618105483174761731073532257032464562280001411972961883778674778312495611690893040325489052604183006790287360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (130769012655233175469990425004679201780743071556795642662650074817237913308705078193943992279481380604409789824789594386734643020146688623378432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-143124451776410281993491541120053308698461577511185654611362149308478947777840059655228636550248897369665180246763440950926652188145084757306468799351526677 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 2678149379179175433625403904095830052469618105483174761731073532257032464562280001411972961883778674778312495611690893040325489052604183006790287360000000000) * (130769012655233175469990425004679201780743071556795642662650074817237913308705078193943992279481380604409789824789594386734643020146688623378432000000000000000000000 : Int) = (355580191084435698990973213451035870821189801457882102530239577377826673945034663316179273532430634541945026107852238582276814015219394090622321636426063280971785951 : Int) * 2678149379179175433625403904095830052469618105483174761731073532257032464562280001411972961883778674778312495611690893040325489052604183006790287360000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082F01LogY) * q11EdgeS002G023082F01LogP6) / ((1 : Rat) - (q11EdgeS002G023082F01LogY ^ 2))))) + ((q11EdgeS002G023082F01LogK : Rat) * L2.lo)) = N3.frac (355580191084435698990973213451035870821189801457882102530239577377826673945034663316179273532430634541945026107852238582276814015219394090622321636426063280971785951) (130769012655233175469990425004679201780743071556795642662650074817237913308705078193943992279481380604409789824789594386734643020146688623378432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (23369235966126235900097711739215691454032742991262426983065794307522037064532570287068671805823671942597292670467140522785063818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1217340626899625197102456320043559114758917320674170346241397060116832938437400000641805891765353943081051134368950405927420676842092810457631948800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13390746895895877168127019520479150262348090527415873808655367661285162322811400007059864809418893373891562478058454465201627445263020915033951436800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1248888173336509440417285596490867130355906399574429817207972175239614541849999660940576644819405095842747069652271388212416454059672 : Int) * 1217340626899625197102456320043559114758917320674170346241397060116832938437400000641805891765353943081051134368950405927420676842092810457631948800000000000 + (8598966236435059145965040240726957036481009589071269731773561970102980359365111980069440591686084296031223927516386213994541726923661531 : Int) * 23369235966126235900097711739215691454032742991262426983065794307522037064532570287068671805823671942597292670467140522785063818359375) * (13390746895895877168127019520479150262348090527415873808655367661285162322811400007059864809418893373891562478058454465201627445263020915033951436800000000000 : Int) = (-715622258882051409778280448398695242281077002259935218254228535582826804790181934933877614845212023286798208216723350241946334535364927078652426004437079703 : Int) * 23369235966126235900097711739215691454032742991262426983065794307522037064532570287068671805823671942597292670467140522785063818359375 * 1217340626899625197102456320043559114758917320674170346241397060116832938437400000641805891765353943081051134368950405927420676842092810457631948800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082F01LogY) * q11EdgeS002G023082F01LogP6) / ((1 : Rat) - (q11EdgeS002G023082F01LogY ^ 2))))) = N3.frac (-715622258882051409778280448398695242281077002259935218254228535582826804790181934933877614845212023286798208216723350241946334535364927078652426004437079703) (13390746895895877168127019520479150262348090527415873808655367661285162322811400007059864809418893373891562478058454465201627445263020915033951436800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13390746895895877168127019520479150262348090527415873808655367661285162322811400007059864809418893373891562478058454465201627445263020915033951436800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1042294525354 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13390746895895877168127019520479150262348090527415873808655367661285162322811400007059864809418893373891562478058454465201627445263020915033951436800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-715622258882051409778280448398695242281077002259935218254228535582826804790181934933877614845212023286798208216723350241946334535364927078652426004437079703 : Int) * 1042294525354 + (1 : Int) * 13390746895895877168127019520479150262348090527415873808655367661285162322811400007059864809418893373891562478058454465201627445263020915033951436800000000000) * (13390746895895877168127019520479150262348090527415873808655367661285162322811400007059864809418893373891562478058454465201627445263020915033951436800000000000 : Int) = (-715622258869204036439781997582887140505158067797842761491265932364157296647196960086969809288760019816440456749704065593268334716101158510700246804437079703 : Int) * 13390746895895877168127019520479150262348090527415873808655367661285162322811400007059864809418893373891562478058454465201627445263020915033951436800000000000 * 1042294525354 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082F01LogY) * q11EdgeS002G023082F01LogP6) / ((1 : Rat) - (q11EdgeS002G023082F01LogY ^ 2))))) + ((q11EdgeS002G023082F01LogUp - q11EdgeS002G023082F01LogDown) / q11EdgeS002G023082F01LogDown)) = N3.frac (-715622258869204036439781997582887140505158067797842761491265932364157296647196960086969809288760019816440456749704065593268334716101158510700246804437079703) (13390746895895877168127019520479150262348090527415873808655367661285162322811400007059864809418893373891562478058454465201627445263020915033951436800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G023082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13390746895895877168127019520479150262348090527415873808655367661285162322811400007059864809418893373891562478058454465201627445263020915033951436800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (130769012655233175469990425004679201780743071556795642662650074817237913308705078193943992279481380604409789824789594386734643020146688623378432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-715622258869204036439781997582887140505158067797842761491265932364157296647196960086969809288760019816440456749704065593268334716101158510700246804437079703 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 13390746895895877168127019520479150262348090527415873808655367661285162322811400007059864809418893373891562478058454465201627445263020915033951436800000000000) * (130769012655233175469990425004679201780743071556795642662650074817237913308705078193943992279481380604409789824789594386734643020146688623378432000000000000000000000 : Int) = (355580191084561161623602497587764024255366148116475873161244823240013206537579827464951871410885029728079058370760331479317157532180898808753558032650405442516080929 : Int) * 13390746895895877168127019520479150262348090527415873808655367661285162322811400007059864809418893373891562478058454465201627445263020915033951436800000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082F01LogY) * q11EdgeS002G023082F01LogP6) / ((1 : Rat) - (q11EdgeS002G023082F01LogY ^ 2))))) + ((q11EdgeS002G023082F01LogUp - q11EdgeS002G023082F01LogDown) / q11EdgeS002G023082F01LogDown)) + ((q11EdgeS002G023082F01LogK : Rat) * L2.hi)) = N3.frac (355580191084561161623602497587764024255366148116475873161244823240013206537579827464951871410885029728079058370760331479317157532180898808753558032650405442516080929) (130769012655233175469990425004679201780743071556795642662650074817237913308705078193943992279481380604409789824789594386734643020146688623378432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (130769012655233175469990425004679201780743071556795642662650074817237913308705078193943992279481380604409789824789594386734643020146688623378432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2989733934406 : Int) * 130769012655233175469990425004679201780743071556795642662650074817237913308705078193943992279481380604409789824789594386734643020146688623378432000000000000000000000 ≤ (355580191084435698990973213451035870821189801457882102530239577377826673945034663316179273532430634541945026107852238582276814015219394090622321636426063280971785951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30731532737877119574317900151515742282380234598972016181544092312687537624338438535204131379728598579693161903633270374020733118784664103913501132871618113858174976 rfl
  have hInt115 : (355580191084435698990973213451035870821189801457882102530239577377826673945034663316179273532430634541945026107852238582276814015219394090622321636426063280971785951 : Int) * 1099511627776 < ((2989733934406 : Int)+1) * 130769012655233175469990425004679201780743071556795642662650074817237913308705078193943992279481380604409789824789594386734643020146688623378432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100037479917356055895672524853163459498362836957823626481105982504550375684366639658739860899752782024716627921156324012713909901362024519464930867128381886141825023 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082F01LogY) * q11EdgeS002G023082F01LogP6) / ((1 : Rat) - (q11EdgeS002G023082F01LogY ^ 2))))) + ((q11EdgeS002G023082F01LogK : Rat) * L2.lo))) = N3.frac (2989733934406) 1099511627776 := root129_rdn_cert (2989733934406 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (130769012655233175469990425004679201780743071556795642662650074817237913308705078193943992279481380604409789824789594386734643020146688623378432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2989733934408 : Int)-1) * 130769012655233175469990425004679201780743071556795642662650074817237913308705078193943992279481380604409789824789594386734643020146688623378432000000000000000000000 < (355580191084561161623602497587764024255366148116475873161244823240013206537579827464951871410885029728079058370760331479317157532180898808753558032650405442516080929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37910143509930436043914404364755924928932448672336906646697034870060420329709886144936389188055535875861380787495349063838808261417766284617619647225739300940283903 rfl
  have hInt119 : (355580191084561161623602497587764024255366148116475873161244823240013206537579827464951871410885029728079058370760331479317157532180898808753558032650405442516080929 : Int) * 1099511627776 ≤ (2989733934408 : Int) * 130769012655233175469990425004679201780743071556795642662650074817237913308705078193943992279481380604409789824789594386734643020146688623378432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92858869145302739426076020639923276851810622884458736015953039947177492978995192049007603091425844728548409037294245322895834758728922338760812352774260699059716096 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082F01LogY) * q11EdgeS002G023082F01LogP6) / ((1 : Rat) - (q11EdgeS002G023082F01LogY ^ 2))))) + ((q11EdgeS002G023082F01LogUp - q11EdgeS002G023082F01LogDown) / q11EdgeS002G023082F01LogDown)) + ((q11EdgeS002G023082F01LogK : Rat) * L2.hi))) = N3.frac (2989733934408) 1099511627776 := root129_rup_cert (2989733934408 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G023082F01LogPositive.lo = N3.frac (1494866967203) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G023082F01LogPositive.hi = N3.frac (373716741801) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2989733934406 : Int) * 549755813888 = (1494866967203 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082F01LogY) * q11EdgeS002G023082F01LogP6) / ((1 : Rat) - (q11EdgeS002G023082F01LogY ^ 2))))) + ((q11EdgeS002G023082F01LogK : Rat) * L2.lo))) = q11EdgeS002G023082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2989733934408 : Int) * 137438953472 = (373716741801 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G023082F01LogY * q11EdgeS002G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082F01LogY) * q11EdgeS002G023082F01LogP6) / ((1 : Rat) - (q11EdgeS002G023082F01LogY ^ 2))))) + ((q11EdgeS002G023082F01LogUp - q11EdgeS002G023082F01LogDown) / q11EdgeS002G023082F01LogDown)) + ((q11EdgeS002G023082F01LogK : Rat) * L2.hi))) = q11EdgeS002G023082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G023082F01LogValue : QI := ⟨((1494866967203 : Rat) / 549755813888), ((373716741801 : Rat) / 137438953472)⟩
theorem q11EdgeS002G023082F01LogValue_exact : logI q11EdgeS002G023082F01LogArgument = q11EdgeS002G023082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G023082F01LogArgument q11EdgeS002G023082F01LogK q11EdgeS002G023082F01LogPositive q11EdgeS002G023082F01LogValue q11EdgeS002G023082F01LogK_exact q11EdgeS002G023082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F01LogArgument = N3.frac (383998919823318355082946913274670700794472681) (25317416714321952595474113293215092025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25317416714321952595474113293215092025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25317416714321952595474113293215092024999999 rfl
  have hInt7 : (0 : Int) * 25317416714321952595474113293215092025000000 < (383998919823318355082946913274670700794472681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383998919823318355082946913274670700794472680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G023082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082F01LogPositive.lo = N3.frac (1494866967203) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G023082F01LogPositive.hi = N3.frac (373716741801) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G023082F01LogValue.lo = N3.frac (1494866967203) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G023082F01LogValue.hi = N3.frac (373716741801) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1494866967203 : Int) * 549755813888 = (1494866967203 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G023082F01LogPositive.lo = q11EdgeS002G023082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (373716741801 : Int) * 137438953472 = (373716741801 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G023082F01LogPositive.hi = q11EdgeS002G023082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G023082F01AtanMagnitude : Rat := ((19574709767762657665709 : Rat) / 910855274550000000000)
def q11EdgeS002G023082F01AtanReduced : Rat := ((910855274550000000000 : Rat) / 19574709767762657665709)
def q11EdgeS002G023082F01AtanRatio : Rat := ((910855274550000000000 : Rat) / 19574709767762657665709)
def q11EdgeS002G023082F01AtanDown : Rat := ((1598835911 : Rat) / 34359738368)
def q11EdgeS002G023082F01AtanUp : Rat := ((51162749153 : Rat) / 1099511627776)
def q11EdgeS002G023082F01AtanIndex : Nat := 0
theorem q11EdgeS002G023082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G023082F01AtanArgument = q11EdgeS002G023082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G023082F01AtanArgument = N3.frac (19574709767762657665709) (910855274550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt5 : (0 : Int) * 910855274550000000000 ≤ (19574709767762657665709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19574709767762657665709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G023082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G023082F01AtanMagnitude = N3.frac (19574709767762657665709) (910855274550000000000) := rfl
  have hInt8 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19574709767762657665709 : Int) * 910855274550000000000 = (19574709767762657665709 : Int) * 910855274550000000000 := rfl
  have hBridge11 : q11EdgeS002G023082F01AtanArgument = q11EdgeS002G023082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G023082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G023082F01AtanMagnitude = q11EdgeS002G023082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G023082F01AtanMagnitude = N3.frac (19574709767762657665709) (910855274550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt5 : (1 : Int) * 910855274550000000000 < (19574709767762657665709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18663854493212657665708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G023082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19574709767762657665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19574709767762657665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 910855274550000000000 * (19574709767762657665709 : Int) = (910855274550000000000 : Int) * 1 * (19574709767762657665709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G023082F01AtanMagnitude) = N3.frac (910855274550000000000) (19574709767762657665709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G023082F01AtanReduced = N3.frac (910855274550000000000) (19574709767762657665709) := rfl
  have hInt14 : (19574709767762657665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19574709767762657665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (910855274550000000000 : Int) * 19574709767762657665709 = (910855274550000000000 : Int) * 19574709767762657665709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G023082F01AtanMagnitude) = q11EdgeS002G023082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G023082F01AtanIndex_exact : atIdx q11EdgeS002G023082F01AtanReduced = q11EdgeS002G023082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G023082F01AtanReduced = N3.frac (910855274550000000000) (19574709767762657665709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19574709767762657665709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19574709767762657665708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (910855274550000000000 : Int) * 8 < (1 : Int) * 19574709767762657665709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12287867571362657665708 rfl
  have hBridge13 : q11EdgeS002G023082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G023082F01AtanIndex]
theorem q11EdgeS002G023082F01AtanRatio_exact : (q11EdgeS002G023082F01AtanReduced - (q11EdgeS002G023082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G023082F01AtanReduced * ((q11EdgeS002G023082F01AtanIndex : Rat) / 4)) = q11EdgeS002G023082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G023082F01AtanReduced = N3.frac (910855274550000000000) (19574709767762657665709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G023082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G023082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G023082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G023082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19574709767762657665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19574709767762657665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((910855274550000000000 : Int) * 1 - (0 : Int) * 19574709767762657665709) * (19574709767762657665709 : Int) = (910855274550000000000 : Int) * 19574709767762657665709 * 1 := rfl
  have hBridge16 : (q11EdgeS002G023082F01AtanReduced - ((q11EdgeS002G023082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (910855274550000000000) (19574709767762657665709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19574709767762657665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (910855274550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19574709767762657665709 * 1 := rfl
  have hBridge22 : (q11EdgeS002G023082F01AtanReduced * ((q11EdgeS002G023082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G023082F01AtanReduced * ((q11EdgeS002G023082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19574709767762657665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19574709767762657665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (910855274550000000000 : Int) * 1 * (19574709767762657665709 : Int) = (910855274550000000000 : Int) * 19574709767762657665709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082F01AtanReduced - ((q11EdgeS002G023082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082F01AtanReduced * ((q11EdgeS002G023082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (910855274550000000000) (19574709767762657665709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G023082F01AtanRatio = N3.frac (910855274550000000000) (19574709767762657665709) := rfl
  have hInt35 : (19574709767762657665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19574709767762657665709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (910855274550000000000 : Int) * 19574709767762657665709 = (910855274550000000000 : Int) * 19574709767762657665709 := rfl
  have hBridge38 : ((q11EdgeS002G023082F01AtanReduced - ((q11EdgeS002G023082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082F01AtanReduced * ((q11EdgeS002G023082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G023082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G023082F01AtanDown_exact : rdn q11EdgeS002G023082F01AtanRatio = q11EdgeS002G023082F01AtanDown := by
  have hBridge1 : q11EdgeS002G023082F01AtanRatio = N3.frac (910855274550000000000) (19574709767762657665709) := rfl
  have hInt2 : 0 < (19574709767762657665709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51162749152 : Int) * 19574709767762657665709 ≤ (910855274550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17580855477280560771232 rfl
  have hInt4 : (910855274550000000000 : Int) * 1099511627776 < ((51162749152 : Int)+1) * 19574709767762657665709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1993854290482096894476 rfl
  have hBridge5 : (rdn q11EdgeS002G023082F01AtanRatio) = N3.frac (51162749152) 1099511627776 := root129_rdn_cert (51162749152 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082F01AtanDown = N3.frac (1598835911) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51162749152 : Int) * 34359738368 = (1598835911 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G023082F01AtanRatio) = q11EdgeS002G023082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G023082F01AtanUp_exact : rup q11EdgeS002G023082F01AtanRatio = q11EdgeS002G023082F01AtanUp := by
  have hBridge1 : q11EdgeS002G023082F01AtanRatio = N3.frac (910855274550000000000) (19574709767762657665709) := rfl
  have hInt2 : 0 < (19574709767762657665709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51162749153 : Int)-1) * 19574709767762657665709 < (910855274550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17580855477280560771231 rfl
  have hInt4 : (910855274550000000000 : Int) * 1099511627776 ≤ (51162749153 : Int) * 19574709767762657665709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1993854290482096894477 rfl
  have hBridge5 : (rup q11EdgeS002G023082F01AtanRatio) = N3.frac (51162749153) 1099511627776 := root129_rup_cert (51162749153 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082F01AtanUp = N3.frac (51162749153) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51162749153 : Int) * 1099511627776 = (51162749153 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G023082F01AtanRatio) = q11EdgeS002G023082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G023082F01AtanH0 : Rat := ((7941244416331556500908083422338967171650741444899114895156055758635438907592935147781767639074698591527057397 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS002G023082F01AtanH1 : Rat := ((2240872060891076765962271447960271530961765971270797775773968157607321212750473500315003 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS002G023082F01AtanH2 : Rat := ((1138573973186041980894494777742826632845670566361697654441037257237 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS002G023082F01AtanH3 : Rat := ((137753892879893726956651251698159053650975199 : Rat) / (693 * 2 ^ 140))
def q11EdgeS002G023082F01AtanH4 : Rat := ((12963501341458795538375 : Rat) / (99 * 2 ^ 70))
def q11EdgeS002G023082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082F01AtanP1 : Rat := ((2556276270303199921 : Rat) / (1 * 2 ^ 70))
def q11EdgeS002G023082F01AtanP2 : Rat := ((6534548370115238426328279532094406241 : Rat) / (1 * 2 ^ 140))
def q11EdgeS002G023082F01AtanP3 : Rat := ((16704110935674035704204743249578532747805142006813106961 : Rat) / (1 * 2 ^ 210))
def q11EdgeS002G023082F01AtanP4 : Rat := ((42700322401375719041862928097606348285729673508426955629235630962339750081 : Rat) / (1 * 2 ^ 280))
def q11EdgeS002G023082F01AtanP5 : Rat := ((109153820888932900319672987993438387416188869113771194138468807448561115407957444069718943601 : Rat) / (1 * 2 ^ 350))
def q11EdgeS002G023082F01AtanP6 : Rat := ((279027322151304908579828078518847190164514687536625093022105672690815430441460925200639340910005350462026655521 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS002G023082F01AtanH6_exact : hsum (-q11EdgeS002G023082F01AtanDown ^ 2) 6 0 = q11EdgeS002G023082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G023082F01AtanDown = N3.frac (1598835911) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1598835911 : Int) * (1598835911 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2556276270303199921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F01AtanDown ^ 2) = (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) := pow_two q11EdgeS002G023082F01AtanDown
  have hBridge8 : (q11EdgeS002G023082F01AtanDown ^ 2) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F01AtanDown ^ 2)) = N3.frac (-2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G023082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G023082F01AtanH5_exact : hsum (-q11EdgeS002G023082F01AtanDown ^ 2) 5 1 = q11EdgeS002G023082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G023082F01AtanDown = N3.frac (1598835911) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1598835911 : Int) * (1598835911 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2556276270303199921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F01AtanDown ^ 2) = (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) := pow_two q11EdgeS002G023082F01AtanDown
  have hBridge8 : (q11EdgeS002G023082F01AtanDown ^ 2) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F01AtanDown ^ 2)) = N3.frac (-2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2556276270303199921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F01AtanDown ^ 2)) * q11EdgeS002G023082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082F01AtanDown ^ 2)) * q11EdgeS002G023082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082F01AtanDown ^ 2)) * q11EdgeS002G023082F01AtanH6)) = q11EdgeS002G023082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F01AtanDown ^ 2) 5 0 q11EdgeS002G023082F01AtanH6 q11EdgeS002G023082F01AtanH5 q11EdgeS002G023082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3592c9153975205d : q11EdgeS002G023082F01AtanH4 = N3.frac (12963501341458795538375) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G023082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F01AtanH4_exact : hsum (-q11EdgeS002G023082F01AtanDown ^ 2) 4 2 = q11EdgeS002G023082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G023082F01AtanDown = N3.frac (1598835911) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1598835911 : Int) * (1598835911 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2556276270303199921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F01AtanDown ^ 2) = (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) := pow_two q11EdgeS002G023082F01AtanDown
  have hBridge8 : (q11EdgeS002G023082F01AtanDown ^ 2) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F01AtanDown ^ 2)) = N3.frac (-2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F01AtanH4 = N3.frac (12963501341458795538375) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_3592c9153975205d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2556276270303199921 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-2556276270303199921 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F01AtanDown ^ 2)) * q11EdgeS002G023082F01AtanH5) = N3.frac (-2556276270303199921) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-2556276270303199921 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12963501341458795538375 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082F01AtanDown ^ 2)) * q11EdgeS002G023082F01AtanH5)) = N3.frac (12963501341458795538375) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12963501341458795538375 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12963501341458795538375 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082F01AtanDown ^ 2)) * q11EdgeS002G023082F01AtanH5)) = q11EdgeS002G023082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F01AtanDown ^ 2) 4 1 q11EdgeS002G023082F01AtanH5 q11EdgeS002G023082F01AtanH4 q11EdgeS002G023082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7e48557a6aa290a3 : q11EdgeS002G023082F01AtanH3 = N3.frac (137753892879893726956651251698159053650975199) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G023082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F01AtanH3_exact : hsum (-q11EdgeS002G023082F01AtanDown ^ 2) 3 3 = q11EdgeS002G023082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G023082F01AtanDown = N3.frac (1598835911) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1598835911 : Int) * (1598835911 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2556276270303199921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F01AtanDown ^ 2) = (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) := pow_two q11EdgeS002G023082F01AtanDown
  have hBridge8 : (q11EdgeS002G023082F01AtanDown ^ 2) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F01AtanDown ^ 2)) = N3.frac (-2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F01AtanH3 = N3.frac (137753892879893726956651251698159053650975199) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_7e48557a6aa290a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F01AtanH4 = N3.frac (12963501341458795538375) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_3592c9153975205d
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2556276270303199921 : Int) * (12963501341458795538375 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-33138290859214818800143587693240452468375 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F01AtanDown ^ 2)) * q11EdgeS002G023082F01AtanH4) = N3.frac (-33138290859214818800143587693240452468375) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-33138290859214818800143587693240452468375 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137753892879893726956651251698159053650975199 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082F01AtanDown ^ 2)) * q11EdgeS002G023082F01AtanH4)) = N3.frac (137753892879893726956651251698159053650975199) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137753892879893726956651251698159053650975199 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137753892879893726956651251698159053650975199 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082F01AtanDown ^ 2)) * q11EdgeS002G023082F01AtanH4)) = q11EdgeS002G023082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F01AtanDown ^ 2) 3 2 q11EdgeS002G023082F01AtanH4 q11EdgeS002G023082F01AtanH3 q11EdgeS002G023082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4d10f981f6eb691e : q11EdgeS002G023082F01AtanH2 = N3.frac (1138573973186041980894494777742826632845670566361697654441037257237) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G023082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F01AtanH2_exact : hsum (-q11EdgeS002G023082F01AtanDown ^ 2) 2 4 = q11EdgeS002G023082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G023082F01AtanDown = N3.frac (1598835911) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1598835911 : Int) * (1598835911 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2556276270303199921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F01AtanDown ^ 2) = (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) := pow_two q11EdgeS002G023082F01AtanDown
  have hBridge8 : (q11EdgeS002G023082F01AtanDown ^ 2) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F01AtanDown ^ 2)) = N3.frac (-2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F01AtanH2 = N3.frac (1138573973186041980894494777742826632845670566361697654441037257237) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_4d10f981f6eb691e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F01AtanH3 = N3.frac (137753892879893726956651251698159053650975199) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_7e48557a6aa290a3
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2556276270303199921 : Int) * (137753892879893726956651251698159053650975199 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-352137007510761263779773153883453421473077704474638171909759279 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F01AtanDown ^ 2)) * q11EdgeS002G023082F01AtanH3) = N3.frac (-352137007510761263779773153883453421473077704474638171909759279) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-352137007510761263779773153883453421473077704474638171909759279 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1138573973186041980894494777742826632845670566361697654441037257237 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082F01AtanDown ^ 2)) * q11EdgeS002G023082F01AtanH3)) = N3.frac (1138573973186041980894494777742826632845670566361697654441037257237) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1138573973186041980894494777742826632845670566361697654441037257237 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1138573973186041980894494777742826632845670566361697654441037257237 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082F01AtanDown ^ 2)) * q11EdgeS002G023082F01AtanH3)) = q11EdgeS002G023082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F01AtanDown ^ 2) 2 3 q11EdgeS002G023082F01AtanH3 q11EdgeS002G023082F01AtanH2 q11EdgeS002G023082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8532ef50c8f751de : q11EdgeS002G023082F01AtanH1 = N3.frac (2240872060891076765962271447960271530961765971270797775773968157607321212750473500315003) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G023082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F01AtanH1_exact : hsum (-q11EdgeS002G023082F01AtanDown ^ 2) 1 5 = q11EdgeS002G023082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G023082F01AtanDown = N3.frac (1598835911) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1598835911 : Int) * (1598835911 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2556276270303199921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F01AtanDown ^ 2) = (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) := pow_two q11EdgeS002G023082F01AtanDown
  have hBridge8 : (q11EdgeS002G023082F01AtanDown ^ 2) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F01AtanDown ^ 2)) = N3.frac (-2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F01AtanH1 = N3.frac (2240872060891076765962271447960271530961765971270797775773968157607321212750473500315003) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_8532ef50c8f751de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F01AtanH2 = N3.frac (1138573973186041980894494777742826632845670566361697654441037257237) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_4d10f981f6eb691e
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2556276270303199921 : Int) * (1138573973186041980894494777742826632845670566361697654441037257237 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-2910509629640310949707054420892806210213927834423371271875175641113236661542315078277 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F01AtanDown ^ 2)) * q11EdgeS002G023082F01AtanH2) = N3.frac (-2910509629640310949707054420892806210213927834423371271875175641113236661542315078277) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-2910509629640310949707054420892806210213927834423371271875175641113236661542315078277 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2240872060891076765962271447960271530961765971270797775773968157607321212750473500315003 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082F01AtanDown ^ 2)) * q11EdgeS002G023082F01AtanH2)) = N3.frac (2240872060891076765962271447960271530961765971270797775773968157607321212750473500315003) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2240872060891076765962271447960271530961765971270797775773968157607321212750473500315003 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2240872060891076765962271447960271530961765971270797775773968157607321212750473500315003 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082F01AtanDown ^ 2)) * q11EdgeS002G023082F01AtanH2)) = q11EdgeS002G023082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F01AtanDown ^ 2) 1 4 q11EdgeS002G023082F01AtanH2 q11EdgeS002G023082F01AtanH1 q11EdgeS002G023082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7bceb1a05274edbe : q11EdgeS002G023082F01AtanH0 = N3.frac (7941244416331556500908083422338967171650741444899114895156055758635438907592935147781767639074698591527057397) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G023082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F01AtanH0_exact : hsum (-q11EdgeS002G023082F01AtanDown ^ 2) 0 6 = q11EdgeS002G023082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G023082F01AtanDown = N3.frac (1598835911) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1598835911 : Int) * (1598835911 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2556276270303199921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F01AtanDown ^ 2) = (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) := pow_two q11EdgeS002G023082F01AtanDown
  have hBridge8 : (q11EdgeS002G023082F01AtanDown ^ 2) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F01AtanDown ^ 2)) = N3.frac (-2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F01AtanH0 = N3.frac (7941244416331556500908083422338967171650741444899114895156055758635438907592935147781767639074698591527057397) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_7bceb1a05274edbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F01AtanH1 = N3.frac (2240872060891076765962271447960271530961765971270797775773968157607321212750473500315003) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_8532ef50c8f751de
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2556276270303199921 : Int) * (2240872060891076765962271447960271530961765971270797775773968157607321212750473500315003 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-5728288074041286823410979882764078209356242568979198594689569840248858053664712180846647451886912384714763 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F01AtanDown ^ 2)) * q11EdgeS002G023082F01AtanH1) = N3.frac (-5728288074041286823410979882764078209356242568979198594689569840248858053664712180846647451886912384714763) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-5728288074041286823410979882764078209356242568979198594689569840248858053664712180846647451886912384714763 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7941244416331556500908083422338967171650741444899114895156055758635438907592935147781767639074698591527057397 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082F01AtanDown ^ 2)) * q11EdgeS002G023082F01AtanH1)) = N3.frac (7941244416331556500908083422338967171650741444899114895156055758635438907592935147781767639074698591527057397) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7941244416331556500908083422338967171650741444899114895156055758635438907592935147781767639074698591527057397 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7941244416331556500908083422338967171650741444899114895156055758635438907592935147781767639074698591527057397 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082F01AtanDown ^ 2)) * q11EdgeS002G023082F01AtanH1)) = q11EdgeS002G023082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F01AtanDown ^ 2) 0 5 q11EdgeS002G023082F01AtanH1 q11EdgeS002G023082F01AtanH0 q11EdgeS002G023082F01AtanH1_exact hBridge33
theorem q11EdgeS002G023082F01AtanP0_exact : (q11EdgeS002G023082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G023082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G023082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5812f14b7ee0ecd1 : q11EdgeS002G023082F01AtanP1 = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G023082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F01AtanP1_exact : (q11EdgeS002G023082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G023082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G023082F01AtanP1 = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_5812f14b7ee0ecd1
  have hBridge2 : q11EdgeS002G023082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082F01AtanDown = N3.frac (1598835911) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1598835911 : Int) * (1598835911 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2556276270303199921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F01AtanDown ^ 2) = (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) := pow_two q11EdgeS002G023082F01AtanDown
  have hBridge10 : (q11EdgeS002G023082F01AtanDown ^ 2) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2556276270303199921 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2556276270303199921 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F01AtanP0 * (q11EdgeS002G023082F01AtanDown ^ 2)) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2556276270303199921 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (2556276270303199921 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F01AtanP0 * (q11EdgeS002G023082F01AtanDown ^ 2)) = q11EdgeS002G023082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F01AtanDown ^ 2) 0 q11EdgeS002G023082F01AtanP0 q11EdgeS002G023082F01AtanP1 q11EdgeS002G023082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_46fa10d0c60c9b34 : q11EdgeS002G023082F01AtanP2 = N3.frac (6534548370115238426328279532094406241) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G023082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F01AtanP2_exact : (q11EdgeS002G023082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G023082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G023082F01AtanP2 = N3.frac (6534548370115238426328279532094406241) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_46fa10d0c60c9b34
  have hBridge2 : q11EdgeS002G023082F01AtanP1 = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_5812f14b7ee0ecd1
  have hBridge3 : q11EdgeS002G023082F01AtanDown = N3.frac (1598835911) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1598835911 : Int) * (1598835911 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2556276270303199921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F01AtanDown ^ 2) = (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) := pow_two q11EdgeS002G023082F01AtanDown
  have hBridge10 : (q11EdgeS002G023082F01AtanDown ^ 2) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2556276270303199921 : Int) * (2556276270303199921 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (6534548370115238426328279532094406241 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F01AtanP1 * (q11EdgeS002G023082F01AtanDown ^ 2)) = N3.frac (6534548370115238426328279532094406241) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6534548370115238426328279532094406241 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (6534548370115238426328279532094406241 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F01AtanP1 * (q11EdgeS002G023082F01AtanDown ^ 2)) = q11EdgeS002G023082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F01AtanDown ^ 2) 1 q11EdgeS002G023082F01AtanP1 q11EdgeS002G023082F01AtanP2 q11EdgeS002G023082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0279a99b8394c12d : q11EdgeS002G023082F01AtanP3 = N3.frac (16704110935674035704204743249578532747805142006813106961) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G023082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F01AtanP3_exact : (q11EdgeS002G023082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G023082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G023082F01AtanP3 = N3.frac (16704110935674035704204743249578532747805142006813106961) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_0279a99b8394c12d
  have hBridge2 : q11EdgeS002G023082F01AtanP2 = N3.frac (6534548370115238426328279532094406241) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_46fa10d0c60c9b34
  have hBridge3 : q11EdgeS002G023082F01AtanDown = N3.frac (1598835911) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1598835911 : Int) * (1598835911 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2556276270303199921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F01AtanDown ^ 2) = (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) := pow_two q11EdgeS002G023082F01AtanDown
  have hBridge10 : (q11EdgeS002G023082F01AtanDown ^ 2) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6534548370115238426328279532094406241 : Int) * (2556276270303199921 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (16704110935674035704204743249578532747805142006813106961 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F01AtanP2 * (q11EdgeS002G023082F01AtanDown ^ 2)) = N3.frac (16704110935674035704204743249578532747805142006813106961) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16704110935674035704204743249578532747805142006813106961 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (16704110935674035704204743249578532747805142006813106961 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F01AtanP2 * (q11EdgeS002G023082F01AtanDown ^ 2)) = q11EdgeS002G023082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F01AtanDown ^ 2) 2 q11EdgeS002G023082F01AtanP2 q11EdgeS002G023082F01AtanP3 q11EdgeS002G023082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5b0de8f977e1a622 : q11EdgeS002G023082F01AtanP4 = N3.frac (42700322401375719041862928097606348285729673508426955629235630962339750081) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G023082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F01AtanP4_exact : (q11EdgeS002G023082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G023082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G023082F01AtanP4 = N3.frac (42700322401375719041862928097606348285729673508426955629235630962339750081) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_5b0de8f977e1a622
  have hBridge2 : q11EdgeS002G023082F01AtanP3 = N3.frac (16704110935674035704204743249578532747805142006813106961) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_0279a99b8394c12d
  have hBridge3 : q11EdgeS002G023082F01AtanDown = N3.frac (1598835911) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1598835911 : Int) * (1598835911 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2556276270303199921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F01AtanDown ^ 2) = (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) := pow_two q11EdgeS002G023082F01AtanDown
  have hBridge10 : (q11EdgeS002G023082F01AtanDown ^ 2) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16704110935674035704204743249578532747805142006813106961 : Int) * (2556276270303199921 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (42700322401375719041862928097606348285729673508426955629235630962339750081 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F01AtanP3 * (q11EdgeS002G023082F01AtanDown ^ 2)) = N3.frac (42700322401375719041862928097606348285729673508426955629235630962339750081) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42700322401375719041862928097606348285729673508426955629235630962339750081 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (42700322401375719041862928097606348285729673508426955629235630962339750081 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F01AtanP3 * (q11EdgeS002G023082F01AtanDown ^ 2)) = q11EdgeS002G023082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F01AtanDown ^ 2) 3 q11EdgeS002G023082F01AtanP3 q11EdgeS002G023082F01AtanP4 q11EdgeS002G023082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fe3692e73523af03 : q11EdgeS002G023082F01AtanP5 = N3.frac (109153820888932900319672987993438387416188869113771194138468807448561115407957444069718943601) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G023082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F01AtanP5_exact : (q11EdgeS002G023082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G023082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G023082F01AtanP5 = N3.frac (109153820888932900319672987993438387416188869113771194138468807448561115407957444069718943601) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_fe3692e73523af03
  have hBridge2 : q11EdgeS002G023082F01AtanP4 = N3.frac (42700322401375719041862928097606348285729673508426955629235630962339750081) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_5b0de8f977e1a622
  have hBridge3 : q11EdgeS002G023082F01AtanDown = N3.frac (1598835911) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1598835911 : Int) * (1598835911 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2556276270303199921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F01AtanDown ^ 2) = (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) := pow_two q11EdgeS002G023082F01AtanDown
  have hBridge10 : (q11EdgeS002G023082F01AtanDown ^ 2) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42700322401375719041862928097606348285729673508426955629235630962339750081 : Int) * (2556276270303199921 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (109153820888932900319672987993438387416188869113771194138468807448561115407957444069718943601 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F01AtanP4 * (q11EdgeS002G023082F01AtanDown ^ 2)) = N3.frac (109153820888932900319672987993438387416188869113771194138468807448561115407957444069718943601) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109153820888932900319672987993438387416188869113771194138468807448561115407957444069718943601 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (109153820888932900319672987993438387416188869113771194138468807448561115407957444069718943601 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F01AtanP4 * (q11EdgeS002G023082F01AtanDown ^ 2)) = q11EdgeS002G023082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F01AtanDown ^ 2) 4 q11EdgeS002G023082F01AtanP4 q11EdgeS002G023082F01AtanP5 q11EdgeS002G023082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e8fc0d2e81190487 : q11EdgeS002G023082F01AtanP6 = N3.frac (279027322151304908579828078518847190164514687536625093022105672690815430441460925200639340910005350462026655521) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS002G023082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F01AtanP6_exact : (q11EdgeS002G023082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G023082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G023082F01AtanP6 = N3.frac (279027322151304908579828078518847190164514687536625093022105672690815430441460925200639340910005350462026655521) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_e8fc0d2e81190487
  have hBridge2 : q11EdgeS002G023082F01AtanP5 = N3.frac (109153820888932900319672987993438387416188869113771194138468807448561115407957444069718943601) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_fe3692e73523af03
  have hBridge3 : q11EdgeS002G023082F01AtanDown = N3.frac (1598835911) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1598835911 : Int) * (1598835911 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2556276270303199921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F01AtanDown ^ 2) = (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanDown) := pow_two q11EdgeS002G023082F01AtanDown
  have hBridge10 : (q11EdgeS002G023082F01AtanDown ^ 2) = N3.frac (2556276270303199921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109153820888932900319672987993438387416188869113771194138468807448561115407957444069718943601 : Int) * (2556276270303199921 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (279027322151304908579828078518847190164514687536625093022105672690815430441460925200639340910005350462026655521 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F01AtanP5 * (q11EdgeS002G023082F01AtanDown ^ 2)) = N3.frac (279027322151304908579828078518847190164514687536625093022105672690815430441460925200639340910005350462026655521) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279027322151304908579828078518847190164514687536625093022105672690815430441460925200639340910005350462026655521 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (279027322151304908579828078518847190164514687536625093022105672690815430441460925200639340910005350462026655521 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F01AtanP5 * (q11EdgeS002G023082F01AtanDown ^ 2)) = q11EdgeS002G023082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F01AtanDown ^ 2) 5 q11EdgeS002G023082F01AtanP5 q11EdgeS002G023082F01AtanP6 q11EdgeS002G023082F01AtanP5_exact hBridge19
def q11EdgeS002G023082F01AtanSeries : QI := ⟨((194865746717658940883981669988857481737034464905504042005220343615405122304755406538511827790850471029531768042193423438406156242282028189089 : Rat) / (45045 * 2 ^ 455)), ((194865746721470434038197730194057875945125409900584869828419994319375041362081164174162333030876565834001375598531927444394159616032792656479 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS002G023082F01AtanShifted : QI := ⟨((194865746717658940883981669988857481737034464905504042005220343615405122304755406538511827790850471029531768042193423438406156242282028189089 : Rat) / (45045 * 2 ^ 455)), ((194865746721470434038197730194057875945125409900584869828419994319375041362081164174162333030876565834001375598531927444394159616032792656479 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS002G023082F01AtanPositive : QI := ⟨((121841285349057810966071022667366746295007463870797080482060740351956398398383490899316486338613446188174606829450545671509194272957759070066800851174443101 : Rat) / (859165191650390625 * 2 ^ 455)), ((121841285349130509429037368424282288633080417880576486704273987780143815885596030234372587549192166678753367055111927413697192357152581207094546714582169507 : Rat) / (859165191650390625 * 2 ^ 455))⟩
def q11EdgeS002G023082F01AtanValue : QI := ⟨((418995738961 : Rat) / 274877906944), ((837991477923 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ac5e2c08607048fa : q11EdgeS002G023082F01AtanSeries.lo = N3.frac (194865746717658940883981669988857481737034464905504042005220343615405122304755406538511827790850471029531768042193423438406156242282028189089) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G023082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53eba44cf39655ca : q11EdgeS002G023082F01AtanSeries.hi = N3.frac (194865746721470434038197730194057875945125409900584869828419994319375041362081164174162333030876565834001375598531927444394159616032792656479) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G023082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F01AtanSeries_exact : atser q11EdgeS002G023082F01AtanRatio = q11EdgeS002G023082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G023082F01AtanRatio q11EdgeS002G023082F01AtanDown q11EdgeS002G023082F01AtanUp q11EdgeS002G023082F01AtanH0 q11EdgeS002G023082F01AtanP6 q11EdgeS002G023082F01AtanSeries
    q11EdgeS002G023082F01AtanDown_exact q11EdgeS002G023082F01AtanUp_exact q11EdgeS002G023082F01AtanH0_exact q11EdgeS002G023082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F01AtanDown = N3.frac (1598835911) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G023082F01AtanUp = N3.frac (51162749153) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G023082F01AtanH0 = N3.frac (7941244416331556500908083422338967171650741444899114895156055758635438907592935147781767639074698591527057397) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_7bceb1a05274edbe
  have hBridge7 : q11EdgeS002G023082F01AtanP6 = N3.frac (279027322151304908579828078518847190164514687536625093022105672690815430441460925200639340910005350462026655521) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_e8fc0d2e81190487
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (1598835911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1598835911 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G023082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1598835911 : Int) * (7941244416331556500908083422338967171650741444899114895156055758635438907592935147781767639074698591527057397 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (12696746750859127416177347885819320328685306571880732666490501896024688082706195284167582092410314919634579694481783667 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanH0) = N3.frac (12696746750859127416177347885819320328685306571880732666490501896024688082706195284167582092410314919634579694481783667) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1598835911 : Int) * (279027322151304908579828078518847190164514687536625093022105672690815430441460925200639340910005350462026655521 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (446118902805672063348001142142060577956472080320500326467458066334887710062730310514067058406287973520828658686201214631 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanP6) = N3.frac (446118902805672063348001142142060577956472080320500326467458066334887710062730310514067058406287973520828658686201214631) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (446118902805672063348001142142060577956472080320500326467458066334887710062730310514067058406287973520828658686201214631 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (446118902805672063348001142142060577956472080320500326467458066334887710062730310514067058406287973520828658686201214631 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanP6) / (13 : Rat)) = N3.frac (446118902805672063348001142142060577956472080320500326467458066334887710062730310514067058406287973520828658686201214631) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((12696746750859127416177347885819320328685306571880732666490501896024688082706195284167582092410314919634579694481783667 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (446118902805672063348001142142060577956472080320500326467458066334887710062730310514067058406287973520828658686201214631 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (194865746717658940883981669988857481737034464905504042005220343615405122304755406538511827790850471029531768042193423438406156242282028189089 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanH0) - ((q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanP6) / (13 : Rat))) = N3.frac (194865746717658940883981669988857481737034464905504042005220343615405122304755406538511827790850471029531768042193423438406156242282028189089) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((12696746750859127416177347885819320328685306571880732666490501896024688082706195284167582092410314919634579694481783667 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (446118902805672063348001142142060577956472080320500326467458066334887710062730310514067058406287973520828658686201214631 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (194865746717658943975585666432164880738682379949983847243571860236472384724239806239283658525571522892016482797769079937748760937656445581919 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanH0) + ((q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanP6) / (13 : Rat))) = N3.frac (194865746717658943975585666432164880738682379949983847243571860236472384724239806239283658525571522892016482797769079937748760937656445581919) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51162749153 : Int) * 34359738368 - (1598835911 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS002G023082F01AtanUp - q11EdgeS002G023082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((194865746717658943975585666432164880738682379949983847243571860236472384724239806239283658525571522892016482797769079937748760937656445581919 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (194865746721470434038197730194057875945125409900584869828419994319375041362081164174162333030876565834001375598531927444394159616032792656479 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanH0) + ((q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G023082F01AtanUp - q11EdgeS002G023082F01AtanDown)) = N3.frac (194865746721470434038197730194057875945125409900584869828419994319375041362081164174162333030876565834001375598531927444394159616032792656479) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G023082F01AtanSeries.lo = N3.frac (194865746717658940883981669988857481737034464905504042005220343615405122304755406538511827790850471029531768042193423438406156242282028189089) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ac5e2c08607048fa
  have hBridge52 : q11EdgeS002G023082F01AtanSeries.hi = N3.frac (194865746721470434038197730194057875945125409900584869828419994319375041362081164174162333030876565834001375598531927444394159616032792656479) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_53eba44cf39655ca
  have hInt53 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (194865746717658940883981669988857481737034464905504042005220343615405122304755406538511827790850471029531768042193423438406156242282028189089 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (194865746717658940883981669988857481737034464905504042005220343615405122304755406538511827790850471029531768042193423438406156242282028189089 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanH0) - ((q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanP6) / (13 : Rat))) = q11EdgeS002G023082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (194865746721470434038197730194057875945125409900584869828419994319375041362081164174162333030876565834001375598531927444394159616032792656479 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (194865746721470434038197730194057875945125409900584869828419994319375041362081164174162333030876565834001375598531927444394159616032792656479 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanH0) + ((q11EdgeS002G023082F01AtanDown * q11EdgeS002G023082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G023082F01AtanUp - q11EdgeS002G023082F01AtanDown)) = q11EdgeS002G023082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1c17dcf518c51eb8 : q11EdgeS002G023082F01AtanShifted.lo = N3.frac (194865746717658940883981669988857481737034464905504042005220343615405122304755406538511827790850471029531768042193423438406156242282028189089) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G023082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b10cce118228db5 : q11EdgeS002G023082F01AtanShifted.hi = N3.frac (194865746721470434038197730194057875945125409900584869828419994319375041362081164174162333030876565834001375598531927444394159616032792656479) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G023082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F01AtanShifted_exact : atanS q11EdgeS002G023082F01AtanReduced = q11EdgeS002G023082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G023082F01AtanReduced q11EdgeS002G023082F01AtanRatio q11EdgeS002G023082F01AtanIndex q11EdgeS002G023082F01AtanSeries q11EdgeS002G023082F01AtanShifted
    q11EdgeS002G023082F01AtanIndex_exact q11EdgeS002G023082F01AtanRatio_exact q11EdgeS002G023082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F01AtanSeries.lo = N3.frac (194865746717658940883981669988857481737034464905504042005220343615405122304755406538511827790850471029531768042193423438406156242282028189089) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ac5e2c08607048fa
  have hBridge5 : q11EdgeS002G023082F01AtanSeries.hi = N3.frac (194865746721470434038197730194057875945125409900584869828419994319375041362081164174162333030876565834001375598531927444394159616032792656479) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_53eba44cf39655ca
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (194865746717658940883981669988857481737034464905504042005220343615405122304755406538511827790850471029531768042193423438406156242282028189089 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (194865746717658940883981669988857481737034464905504042005220343615405122304755406538511827790850471029531768042193423438406156242282028189089 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G023082F01AtanSeries.lo) = N3.frac (194865746717658940883981669988857481737034464905504042005220343615405122304755406538511827790850471029531768042193423438406156242282028189089) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (194865746721470434038197730194057875945125409900584869828419994319375041362081164174162333030876565834001375598531927444394159616032792656479 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (194865746721470434038197730194057875945125409900584869828419994319375041362081164174162333030876565834001375598531927444394159616032792656479 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G023082F01AtanSeries.hi) = N3.frac (194865746721470434038197730194057875945125409900584869828419994319375041362081164174162333030876565834001375598531927444394159616032792656479) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G023082F01AtanShifted.lo = N3.frac (194865746717658940883981669988857481737034464905504042005220343615405122304755406538511827790850471029531768042193423438406156242282028189089) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1c17dcf518c51eb8
  have hBridge17 : q11EdgeS002G023082F01AtanShifted.hi = N3.frac (194865746721470434038197730194057875945125409900584869828419994319375041362081164174162333030876565834001375598531927444394159616032792656479) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_0b10cce118228db5
  have hInt18 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (194865746717658940883981669988857481737034464905504042005220343615405122304755406538511827790850471029531768042193423438406156242282028189089 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (194865746717658940883981669988857481737034464905504042005220343615405122304755406538511827790850471029531768042193423438406156242282028189089 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G023082F01AtanSeries.lo) = q11EdgeS002G023082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (194865746721470434038197730194057875945125409900584869828419994319375041362081164174162333030876565834001375598531927444394159616032792656479 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (194865746721470434038197730194057875945125409900584869828419994319375041362081164174162333030876565834001375598531927444394159616032792656479 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G023082F01AtanSeries.hi) = q11EdgeS002G023082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G023082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_651bcfaf056c7440 : q11EdgeS002G023082F01AtanPositive.lo = N3.frac (121841285349057810966071022667366746295007463870797080482060740351956398398383490899316486338613446188174606829450545671509194272957759070066800851174443101) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G023082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a20f4bb198ca2fd : q11EdgeS002G023082F01AtanPositive.hi = N3.frac (121841285349130509429037368424282288633080417880576486704273987780143815885596030234372587549192166678753367055111927413697192357152581207094546714582169507) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G023082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F01AtanPositive_exact : atanP q11EdgeS002G023082F01AtanMagnitude = q11EdgeS002G023082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G023082F01AtanMagnitude q11EdgeS002G023082F01AtanReduced q11EdgeS002G023082F01AtanShifted q11EdgeS002G023082F01AtanPositive
    q11EdgeS002G023082F01AtanReduced_exact q11EdgeS002G023082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F01AtanMagnitude = N3.frac (19574709767762657665709) (910855274550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt7 : (1 : Int) * 910855274550000000000 < (19574709767762657665709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18663854493212657665708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G023082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G023082F01AtanShifted.lo = N3.frac (194865746717658940883981669988857481737034464905504042005220343615405122304755406538511827790850471029531768042193423438406156242282028189089) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1c17dcf518c51eb8
  have hBridge24 : q11EdgeS002G023082F01AtanShifted.hi = N3.frac (194865746721470434038197730194057875945125409900584869828419994319375041362081164174162333030876565834001375598531927444394159616032792656479) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_0b10cce118228db5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (194865746721470434038197730194057875945125409900584869828419994319375041362081164174162333030876565834001375598531927444394159616032792656479 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (121841285349057810966071022667366746295007463870797080482060740351956398398383490899316486338613446188174606829450545671509194272957759070066800851174443101 : Int) * 100000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082F01AtanShifted.hi) = N3.frac (121841285349057810966071022667366746295007463870797080482060740351956398398383490899316486338613446188174606829450545671509194272957759070066800851174443101) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (194865746717658940883981669988857481737034464905504042005220343615405122304755406538511827790850471029531768042193423438406156242282028189089 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (121841285349130509429037368424282288633080417880576486704273987780143815885596030234372587549192166678753367055111927413697192357152581207094546714582169507 : Int) * 200000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082F01AtanShifted.lo) = N3.frac (121841285349130509429037368424282288633080417880576486704273987780143815885596030234372587549192166678753367055111927413697192357152581207094546714582169507) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G023082F01AtanPositive.lo = N3.frac (121841285349057810966071022667366746295007463870797080482060740351956398398383490899316486338613446188174606829450545671509194272957759070066800851174443101) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_651bcfaf056c7440
  have hBridge46 : q11EdgeS002G023082F01AtanPositive.hi = N3.frac (121841285349130509429037368424282288633080417880576486704273987780143815885596030234372587549192166678753367055111927413697192357152581207094546714582169507) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_8a20f4bb198ca2fd
  have hInt47 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (121841285349057810966071022667366746295007463870797080482060740351956398398383490899316486338613446188174606829450545671509194272957759070066800851174443101 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (121841285349057810966071022667366746295007463870797080482060740351956398398383490899316486338613446188174606829450545671509194272957759070066800851174443101 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082F01AtanShifted.hi) = q11EdgeS002G023082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (121841285349130509429037368424282288633080417880576486704273987780143815885596030234372587549192166678753367055111927413697192357152581207094546714582169507 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (121841285349130509429037368424282288633080417880576486704273987780143815885596030234372587549192166678753367055111927413697192357152581207094546714582169507 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082F01AtanShifted.lo) = q11EdgeS002G023082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G023082F01AtanValue_exact : atanI q11EdgeS002G023082F01AtanArgument = q11EdgeS002G023082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G023082F01AtanArgument q11EdgeS002G023082F01AtanMagnitude q11EdgeS002G023082F01AtanPositive q11EdgeS002G023082F01AtanValue
    q11EdgeS002G023082F01AtanMagnitude_exact q11EdgeS002G023082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F01AtanArgument = N3.frac (19574709767762657665709) (910855274550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt7 : (0 : Int) * 910855274550000000000 ≤ (19574709767762657665709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19574709767762657665709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G023082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082F01AtanPositive.lo = N3.frac (121841285349057810966071022667366746295007463870797080482060740351956398398383490899316486338613446188174606829450545671509194272957759070066800851174443101) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_651bcfaf056c7440
  have hBridge10 : q11EdgeS002G023082F01AtanPositive.hi = N3.frac (121841285349130509429037368424282288633080417880576486704273987780143815885596030234372587549192166678753367055111927413697192357152581207094546714582169507) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_8a20f4bb198ca2fd
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1675982955844 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) ≤ (121841285349057810966071022667366746295007463870797080482060740351956398398383490899316486338613446188174606829450545671509194272957759070066800851174443101 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43681671859910597199535027560679959826927191413364433723547191353620441127691121594596388127656048991740816899073387197611701784087908131634255310803173376 rfl
  have hInt13 : (121841285349057810966071022667366746295007463870797080482060740351956398398383490899316486338613446188174606829450545671509194272957759070066800851174443101 : Int) * 1099511627776 < ((1675982955844 : Int)+1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36251068217959550224279159271144171642701165745229907158727530380002353630775698366898426031038970077313254843490724093931428416988623068365744689196826623 rfl
  have hBridge14 : (rdn q11EdgeS002G023082F01AtanPositive.lo) = N3.frac (1675982955844) 1099511627776 := root129_rdn_cert (1675982955844 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1675982955846 : Int)-1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) < (121841285349130509429037368424282288633080417880576486704273987780143815885596030234372587549192166678753367055111927413697192357152581207094546714582169507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 43681737134980526468359605817294390690639992323200541998665536186744435535186803956714691552538957971637670690961821269886957777187153683114070347121426431 rfl
  have hInt17 : (121841285349130509429037368424282288633080417880576486704273987780143815885596030234372587549192166678753367055111927413697192357152581207094546714582169507 : Int) * 1099511627776 ≤ (1675982955846 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36251002942889620955454581014529740778988364835393798883609185546878359223280016004780122606156061097416401051602290021656172423889377516885929652878573568 rfl
  have hBridge18 : (rup q11EdgeS002G023082F01AtanPositive.hi) = N3.frac (1675982955846) 1099511627776 := root129_rup_cert (1675982955846 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G023082F01AtanValue.lo = N3.frac (418995738961) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G023082F01AtanValue.hi = N3.frac (837991477923) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1675982955844 : Int) * 274877906944 = (418995738961 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G023082F01AtanPositive.lo) = q11EdgeS002G023082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1675982955846 : Int) * 549755813888 = (837991477923 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G023082F01AtanPositive.hi) = q11EdgeS002G023082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G023082F01 : EV := ⟨⟨((460363871455 : Rat) / 274877906944), ((920727742913 : Rat) / 549755813888)⟩, ⟨((1494866967203 : Rat) / 1099511627776), ((373716741801 : Rat) / 274877906944)⟩, ⟨((418995738961 : Rat) / 274877906944), ((837991477923 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G023082F01AtU_exact : edge q11EdgeS002G023082F01U q11EdgeS002G023082Y = q11EdgeS002G023082F01 := by
  refine q11Edge082_exact q11EdgeS002G023082F01U q11EdgeS002G023082Y q11EdgeS002G023082F01LogArgument q11EdgeS002G023082F01AtanArgument q11EdgeS002G023082F01LogValue q11EdgeS002G023082F01AtanValue q11EdgeS002G023082F01
    q11EdgeS002G023082F01LogArgument_exact q11EdgeS002G023082F01AtanArgument_exact q11EdgeS002G023082F01LogValue_exact q11EdgeS002G023082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F01U = N3.frac (19574709767762657665709) (5031641552646805205000) := rfl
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
  have hInt18 : (0 : Int) * 5031641552646805205000 ≤ (19574709767762657665709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19574709767762657665709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G023082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006328310529361041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006328310529361040 rfl
  have hInt22 : (0 : Int) * 1006328310529361041 ≤ (182171054910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182171054910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G023082F01LogValue.lo = N3.frac (1494866967203) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G023082F01LogValue.hi = N3.frac (373716741801) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1494866967203 : Int) * (1099511627776 : Int) = (1494866967203 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F01LogValue.lo) = N3.frac (1494866967203) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (373716741801 : Int) * (274877906944 : Int) = (373716741801 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F01LogValue.hi) = N3.frac (373716741801) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G023082F01AtanValue.lo = N3.frac (418995738961) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G023082F01AtanValue.hi = N3.frac (837991477923) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1494866967203 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (395355339427 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F01LogValue.lo) - (1 : Rat)) = N3.frac (395355339427) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19574709767762657665709 : Int) * (395355339427 : Int) * (5532348393936048792155539374080000 : Int) = (7738966024418817863801985193608743 : Int) * 5031641552646805205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F01LogValue.lo) - (1 : Rat))) = N3.frac (7738966024418817863801985193608743) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2161073591381269059435757568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (182171054910000000 : Int) * (418995738961 : Int) * (2161073591381269059435757568 : Int) = (596319498197815291785234375 : Int) * 1006328310529361041 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G023082Y * q11EdgeS002G023082F01AtanValue.lo) = N3.frac (596319498197815291785234375) (2161073591381269059435757568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2161073591381269059435757568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7738966024418817863801985193608743 : Int) * 2161073591381269059435757568 + (596319498197815291785234375 : Int) * 5532348393936048792155539374080000) * (5532348393936048792155539374080000 : Int) = (9265543939805225010772185193608743 : Int) * 5532348393936048792155539374080000 * 2161073591381269059435757568 := rfl
  have hBridge57 : ((q11EdgeS002G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F01AtanValue.lo)) = N3.frac (9265543939805225010772185193608743) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((373716741801 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (98838834857 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F01LogValue.hi) - (1 : Rat)) = N3.frac (98838834857) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1383087098484012198038884843520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19574709767762657665709 : Int) * (98838834857 : Int) * (1383087098484012198038884843520000 : Int) = (1934741506109598143392436962818613 : Int) * 5031641552646805205000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F01LogValue.hi) - (1 : Rat))) = N3.frac (1934741506109598143392436962818613) (1383087098484012198038884843520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4322147182762538118871515136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (182171054910000000 : Int) * (837991477923 : Int) * (4322147182762538118871515136 : Int) = (1192638996397053794936953125 : Int) * 1006328310529361041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G023082Y * q11EdgeS002G023082F01AtanValue.hi) = N3.frac (1192638996397053794936953125) (4322147182762538118871515136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1383087098484012198038884843520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4322147182762538118871515136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1383087098484012198038884843520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1934741506109598143392436962818613 : Int) * 4322147182762538118871515136 + (1192638996397053794936953125 : Int) * 1383087098484012198038884843520000) * (1383087098484012198038884843520000 : Int) = (2316385984956655357772261962818613 : Int) * 1383087098484012198038884843520000 * 4322147182762538118871515136 := rfl
  have hBridge77 : ((q11EdgeS002G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F01AtanValue.hi)) = N3.frac (2316385984956655357772261962818613) (1383087098484012198038884843520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5532348393936048792155539374080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1841455485820 : Int) * 5532348393936048792155539374080000 ≤ (9265543939805225010772185193608743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4291641414069513828649612049645568 rfl
  have hInt80 : (9265543939805225010772185193608743 : Int) * 1099511627776 < ((1841455485820 : Int)+1) * 5532348393936048792155539374080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1240706979866534963505927324434431 rfl
  have hBridge81 : (rdn ((q11EdgeS002G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F01AtanValue.lo))) = N3.frac (1841455485820) 1099511627776 := root129_rdn_cert (1841455485820 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1383087098484012198038884843520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1841455485826 : Int)-1) * 1383087098484012198038884843520000 < (2316385984956655357772261962818613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38878093890602074831265556594687 rfl
  have hInt84 : (2316385984956655357772261962818613 : Int) * 1099511627776 ≤ (1841455485826 : Int) * 1383087098484012198038884843520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1344209004593410123207619286925312 rfl
  have hBridge85 : (rup ((q11EdgeS002G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F01AtanValue.hi))) = N3.frac (1841455485826) 1099511627776 := root129_rup_cert (1841455485826 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G023082F01.g.lo = N3.frac (460363871455) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1841455485820 : Int) * 274877906944 = (460363871455 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F01AtanValue.lo))) = q11EdgeS002G023082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G023082F01.g.hi = N3.frac (920727742913) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1841455485826 : Int) * 549755813888 = (920727742913 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F01AtanValue.hi))) = q11EdgeS002G023082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G023082F01.l.lo = N3.frac (1494866967203) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1494866967203 : Int) * 1099511627776 = (1494866967203 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F01LogValue.lo) = q11EdgeS002G023082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G023082F01.l.hi = N3.frac (373716741801) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (373716741801 : Int) * 274877906944 = (373716741801 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F01LogValue.hi) = q11EdgeS002G023082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G023082F01.a.lo = N3.frac (418995738961) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (418995738961 : Int) * 274877906944 = (418995738961 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G023082F01AtanValue.lo = q11EdgeS002G023082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G023082F01.a.hi = N3.frac (837991477923) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (837991477923 : Int) * 549755813888 = (837991477923 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G023082F01AtanValue.hi = q11EdgeS002G023082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G023082F01_exact : edge (q11EdgeS002G023082X + frequencyEdge 1) q11EdgeS002G023082Y = q11EdgeS002G023082F01 := by
  rw [q11EdgeS002G023082F01U_exact]
  exact q11EdgeS002G023082F01AtU_exact

end Li2Lean.P0.Q11Data
end
