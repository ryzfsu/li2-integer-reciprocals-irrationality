/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G017.Coordinates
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
def q11EdgeS000G017082F01U : Rat := ((4883304009774323444989 : Rat) / 1250225225792208805000)
def q11EdgeS000G017082F01LogArgument : Rat := ((23848134435099138390830151119261632909210121 : Rat) / 1563063115207179488583807040719528025000000)
def q11EdgeS000G017082F01AtanArgument : Rat := ((4883304009774323444989 : Rat) / 38423732525000000000)
theorem q11EdgeS000G017082F01U_exact : q11EdgeS000G017082X + frequencyEdge 1 = q11EdgeS000G017082F01U := by
  have hBridge1 : q11EdgeS000G017082X = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007966171086010237489 : Int) * 2 + (3 : Int) * 1250225225792208805000) * (1250225225792208805000 : Int) = (4883304009774323444989 : Int) * 1250225225792208805000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G017082X + frequencyEdge 1) = N3.frac (4883304009774323444989) (1250225225792208805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G017082F01U = N3.frac (4883304009774323444989) (1250225225792208805000) := rfl
  have hInt9 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4883304009774323444989 : Int) * 1250225225792208805000 = (4883304009774323444989 : Int) * 1250225225792208805000 := rfl
  have hBridge12 : (q11EdgeS000G017082X + frequencyEdge 1) = q11EdgeS000G017082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G017082F01LogArgument_exact : q11EdgeS000G017082F01U ^ 2 + q11EdgeS000G017082Y ^ 2 = q11EdgeS000G017082F01LogArgument := by
  have hBridge1 : q11EdgeS000G017082F01U = N3.frac (4883304009774323444989) (1250225225792208805000) := rfl
  have hInt2 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4883304009774323444989 : Int) * (4883304009774323444989 : Int) * (1563063115207179488583807040719528025000000 : Int) = (23846658051877985647954526119261632909210121 : Int) * 1250225225792208805000 * 1250225225792208805000 := rfl
  have hBridge6 : (q11EdgeS000G017082F01U * q11EdgeS000G017082F01U) = N3.frac (23846658051877985647954526119261632909210121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F01U ^ 2) = (q11EdgeS000G017082F01U * q11EdgeS000G017082F01U) := pow_two q11EdgeS000G017082F01U
  have hBridge8 : (q11EdgeS000G017082F01U ^ 2) = N3.frac (23846658051877985647954526119261632909210121) (1563063115207179488583807040719528025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt10 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7684746505000000 : Int) * (7684746505000000 : Int) * (62522524608287179543352281628781121 : Int) = (59055328846109715025000000000000 : Int) * 250045045158441761 * 250045045158441761 := rfl
  have hBridge14 : (q11EdgeS000G017082Y * q11EdgeS000G017082Y) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G017082Y ^ 2) = (q11EdgeS000G017082Y * q11EdgeS000G017082Y) := pow_two q11EdgeS000G017082Y
  have hBridge16 : (q11EdgeS000G017082Y ^ 2) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := hBridge15.trans hBridge14
  have hInt17 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23846658051877985647954526119261632909210121 : Int) * 62522524608287179543352281628781121 + (59055328846109715025000000000000 : Int) * 1563063115207179488583807040719528025000000) * (1563063115207179488583807040719528025000000 : Int) = (23848134435099138390830151119261632909210121 : Int) * 1563063115207179488583807040719528025000000 * 62522524608287179543352281628781121 := rfl
  have hBridge21 : ((q11EdgeS000G017082F01U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = N3.frac (23848134435099138390830151119261632909210121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G017082F01LogArgument = N3.frac (23848134435099138390830151119261632909210121) (1563063115207179488583807040719528025000000) := rfl
  have hInt23 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23848134435099138390830151119261632909210121 : Int) * 1563063115207179488583807040719528025000000 = (23848134435099138390830151119261632909210121 : Int) * 1563063115207179488583807040719528025000000 := rfl
  have hBridge26 : ((q11EdgeS000G017082F01U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = q11EdgeS000G017082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G017082F01AtanArgument_exact : q11EdgeS000G017082F01U / q11EdgeS000G017082Y = q11EdgeS000G017082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G017082F01U = N3.frac (4883304009774323444989) (1250225225792208805000) := rfl
  have hBridge2 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7684746505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4883304009774323444989 : Int) * 250045045158441761 * (38423732525000000000 : Int) = (4883304009774323444989 : Int) * 1250225225792208805000 * (7684746505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G017082F01U / q11EdgeS000G017082Y) = N3.frac (4883304009774323444989) (38423732525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G017082F01AtanArgument = N3.frac (4883304009774323444989) (38423732525000000000) := rfl
  have hInt10 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4883304009774323444989 : Int) * 38423732525000000000 = (4883304009774323444989 : Int) * 38423732525000000000 := rfl
  have hBridge13 : (q11EdgeS000G017082F01U / q11EdgeS000G017082Y) = q11EdgeS000G017082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G017082F01LogK : Int := 4
def q11EdgeS000G017082F01LogDown : Rat := ((524237090481 : Rat) / 549755813888)
def q11EdgeS000G017082F01LogUp : Rat := ((1048474180963 : Rat) / 1099511627776)
def q11EdgeS000G017082F01LogY : Rat := ((-25518723407 : Rat) / 1073992904369)
theorem q11EdgeS000G017082F01LogK_exact : logRed q11EdgeS000G017082F01LogArgument = q11EdgeS000G017082F01LogK := by
  have hBridge1 : q11EdgeS000G017082F01LogArgument = N3.frac (23848134435099138390830151119261632909210121) (1563063115207179488583807040719528025000000) := rfl
  have hInt2 : (1563063115207179488583807040719528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-376447146768592476548672093965486749363719 : Int) * 23848134435099138390830151119261632909210121 + (5743569838289568824662172853623880410182865 : Int) * 1563063115207179488583807040719528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G017082F01LogArgument.num = (23848134435099138390830151119261632909210121 : Int) ∧ q11EdgeS000G017082F01LogArgument.den = (1563063115207179488583807040719528025000000 : Nat) := N3.canonical hInt2 (-376447146768592476548672093965486749363719) (5743569838289568824662172853623880410182865) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23848134435099138390830151119261632909210121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23848134435099138390830151119261632909210121 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23848134435099138390830151119261632909210121 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563063115207179488583807040719528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563063115207179488583807040719528025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563063115207179488583807040719528025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25009009843314871817340912651512448400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23848134435099138390830151119261632909210121 : Int) * 1 * (25009009843314871817340912651512448400000000 : Int) = (23848134435099138390830151119261632909210121 : Int) * 1563063115207179488583807040719528025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G017082F01LogArgument / pow2z (4 : Int)) = N3.frac (23848134435099138390830151119261632909210121) (25009009843314871817340912651512448400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25009009843314871817340912651512448400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25009009843314871817340912651512448399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23848134435099138390830151119261632909210121 : Int) * 3 ≤ (4 : Int) * 25009009843314871817340912651512448400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28491636067962072096873197248264894872369637 rfl
  have hBridge42 : (q11EdgeS000G017082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25009009843314871817340912651512448400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25009009843314871817340912651512448399999999 rfl
  have hInt45 : (2 : Int) * 25009009843314871817340912651512448400000000 ≤ (23848134435099138390830151119261632909210121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21526383618667671537808628054760001927630363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G017082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G017082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G017082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23848134435099138390830151119261632909210121 : Int) - (Nat.log2 1563063115207179488583807040719528025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G017082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G017082F01LogDown_exact : rdn (q11EdgeS000G017082F01LogArgument / pow2z q11EdgeS000G017082F01LogK) = q11EdgeS000G017082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G017082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G017082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F01LogArgument = N3.frac (23848134435099138390830151119261632909210121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25009009843314871817340912651512448400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23848134435099138390830151119261632909210121 : Int) * 1 * (25009009843314871817340912651512448400000000 : Int) = (23848134435099138390830151119261632909210121 : Int) * 1563063115207179488583807040719528025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F01LogArgument / pow2z q11EdgeS000G017082F01LogK) = N3.frac (23848134435099138390830151119261632909210121) (25009009843314871817340912651512448400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25009009843314871817340912651512448400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048474180962 : Int) * 25009009843314871817340912651512448400000000 ≤ (23848134435099138390830151119261632909210121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16575700276222868051328240492103202323920896 rfl
  have hInt18 : (23848134435099138390830151119261632909210121 : Int) * 1099511627776 < ((1048474180962 : Int)+1) * 25009009843314871817340912651512448400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8433309567092003766012672159409246076079103 rfl
  have hBridge19 : (rdn (q11EdgeS000G017082F01LogArgument / pow2z q11EdgeS000G017082F01LogK)) = N3.frac (1048474180962) 1099511627776 := root129_rdn_cert (1048474180962 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082F01LogDown = N3.frac (524237090481) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048474180962 : Int) * 549755813888 = (524237090481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G017082F01LogArgument / pow2z q11EdgeS000G017082F01LogK)) = q11EdgeS000G017082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082F01LogUp_exact : rup (q11EdgeS000G017082F01LogArgument / pow2z q11EdgeS000G017082F01LogK) = q11EdgeS000G017082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G017082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G017082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F01LogArgument = N3.frac (23848134435099138390830151119261632909210121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25009009843314871817340912651512448400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23848134435099138390830151119261632909210121 : Int) * 1 * (25009009843314871817340912651512448400000000 : Int) = (23848134435099138390830151119261632909210121 : Int) * 1563063115207179488583807040719528025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F01LogArgument / pow2z q11EdgeS000G017082F01LogK) = N3.frac (23848134435099138390830151119261632909210121) (25009009843314871817340912651512448400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25009009843314871817340912651512448400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048474180963 : Int)-1) * 25009009843314871817340912651512448400000000 < (23848134435099138390830151119261632909210121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16575700276222868051328240492103202323920895 rfl
  have hInt18 : (23848134435099138390830151119261632909210121 : Int) * 1099511627776 ≤ (1048474180963 : Int) * 25009009843314871817340912651512448400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8433309567092003766012672159409246076079104 rfl
  have hBridge19 : (rup (q11EdgeS000G017082F01LogArgument / pow2z q11EdgeS000G017082F01LogK)) = N3.frac (1048474180963) 1099511627776 := root129_rup_cert (1048474180963 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082F01LogUp = N3.frac (1048474180963) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048474180963 : Int) * 1099511627776 = (1048474180963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G017082F01LogArgument / pow2z q11EdgeS000G017082F01LogK)) = q11EdgeS000G017082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082F01LogY_exact : logCoordinate q11EdgeS000G017082F01LogDown = q11EdgeS000G017082F01LogY := by
  have hBridge1 : q11EdgeS000G017082F01LogDown = N3.frac (524237090481) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((524237090481 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-25518723407 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G017082F01LogDown - (1 : Rat)) = N3.frac (-25518723407) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((524237090481 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1073992904369 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G017082F01LogDown + (1 : Rat)) = N3.frac (1073992904369) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25518723407 : Int) * 549755813888 * (1073992904369 : Int) = (-25518723407 : Int) * 549755813888 * (1073992904369 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G017082F01LogDown - (1 : Rat)) / (q11EdgeS000G017082F01LogDown + (1 : Rat))) = N3.frac (-25518723407) (1073992904369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G017082F01LogDown = ((q11EdgeS000G017082F01LogDown - (1 : Rat)) / (q11EdgeS000G017082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G017082F01LogDown = N3.frac (-25518723407) (1073992904369) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G017082F01LogY = N3.frac (-25518723407) (1073992904369) := rfl
  have hInt23 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25518723407 : Int) * 1073992904369 = (-25518723407 : Int) * 1073992904369 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G017082F01LogDown = q11EdgeS000G017082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G017082F01LogH0 : Rat := ((1010883409853044091439397317035328374878572937414205545937213515410463520143355158486739588570513511449547596229144720703924 : Rat) / 1010693144251916803796627420328749599921803328760529200982868617867367163825172973215706368048836406503739742176093940116495)
def q11EdgeS000G017082F01LogH1 : Rat := ((292174552932384123538075177390303982209918920095254312743399634512771795088945266651026595132833221 : Rat) / 876226726124607266374651706583207741594993705875177111980673902513587638248751195744105049647069295)
def q11EdgeS000G017082F01LogH2 : Rat := ((151991339716462957431327809838798358135950190167613083664619352567029578144 : Rat) / 759650226126080116309764441737622409672291795317560604476486270487814054095)
def q11EdgeS000G017082F01LogH3 : Rat := ((18824937846027157574365399793081430772080364101785 : Rat) / 131716700449363002839772767876700086763927201430179)
def q11EdgeS000G017082F01LogH4 : Rat := ((12693929192183466499358612 : Rat) / 114192615104861037949527939)
def q11EdgeS000G017082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082F01LogP1 : Rat := ((651205244322969687649 : Rat) / 1153460758634959979288161)
def q11EdgeS000G017082F01LogP2 : Rat := ((424068270233738644604451081852092623147201 : Rat) / 1330471721710737402421947150269697846100274761921)
def q11EdgeS000G017082F01LogP3 : Rat := ((276155481527180907871113144512956133628043562036912574318620449 : Rat) / 1534646921466828517797503922702267494287458172358708291871689435328917281)
def q11EdgeS000G017082F01LogP4 : Rat := ((179833897819035185353742563142816517993834353770364724343852371570439901418114134401 : Rat) / 1770155002271933871463942841582237861808068092677125478748836166694116440906568072210313231610241)
def q11EdgeS000G017082F01LogP5 : Rat := ((117108777366796773530185128284842292638797401437199149630391584022648966109791823474986672982122975713249 : Rat) / 2041804331822054149084095798643938585700612785374806466632057813873469017828632269122639127371386679805534832678977656801)
def q11EdgeS000G017082F01LogP6 : Rat := ((76261849977509155652247582480606908634667976024254671632816734334551605191227990721285876144202191574826353904770442520961601 : Rat) / 2355141173567614136163795057949928056362842386769702362387508015118459725849173899166670999665608019242558325689965017159800204781439047740432961)
theorem q11EdgeS000G017082F01LogH6_exact : hsum (q11EdgeS000G017082F01LogY ^ 2) 6 0 = q11EdgeS000G017082F01LogH6 := by
  have hBridge1 : q11EdgeS000G017082F01LogY = N3.frac (-25518723407) (1073992904369) := rfl
  have hInt2 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25518723407 : Int) * (-25518723407 : Int) * (1153460758634959979288161 : Int) = (651205244322969687649 : Int) * 1073992904369 * 1073992904369 := rfl
  have hBridge6 : (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) = N3.frac (651205244322969687649) (1153460758634959979288161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F01LogY ^ 2) = (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) := pow_two q11EdgeS000G017082F01LogY
  have hBridge8 : (q11EdgeS000G017082F01LogY ^ 2) = N3.frac (651205244322969687649) (1153460758634959979288161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G017082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G017082F01LogH5_exact : hsum (q11EdgeS000G017082F01LogY ^ 2) 5 1 = q11EdgeS000G017082F01LogH5 := by
  have hBridge1 : q11EdgeS000G017082F01LogY = N3.frac (-25518723407) (1073992904369) := rfl
  have hInt2 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25518723407 : Int) * (-25518723407 : Int) * (1153460758634959979288161 : Int) = (651205244322969687649 : Int) * 1073992904369 * 1073992904369 := rfl
  have hBridge6 : (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) = N3.frac (651205244322969687649) (1153460758634959979288161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F01LogY ^ 2) = (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) := pow_two q11EdgeS000G017082F01LogY
  have hBridge8 : (q11EdgeS000G017082F01LogY ^ 2) = N3.frac (651205244322969687649) (1153460758634959979288161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (651205244322969687649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1153460758634959979288161 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G017082F01LogY ^ 2) * q11EdgeS000G017082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082F01LogY ^ 2) * q11EdgeS000G017082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082F01LogY ^ 2) * q11EdgeS000G017082F01LogH6)) = q11EdgeS000G017082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F01LogY ^ 2) 5 0 q11EdgeS000G017082F01LogH6 q11EdgeS000G017082F01LogH5 q11EdgeS000G017082F01LogH6_exact hBridge32
theorem q11EdgeS000G017082F01LogH4_exact : hsum (q11EdgeS000G017082F01LogY ^ 2) 4 2 = q11EdgeS000G017082F01LogH4 := by
  have hBridge1 : q11EdgeS000G017082F01LogY = N3.frac (-25518723407) (1073992904369) := rfl
  have hInt2 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25518723407 : Int) * (-25518723407 : Int) * (1153460758634959979288161 : Int) = (651205244322969687649 : Int) * 1073992904369 * 1073992904369 := rfl
  have hBridge6 : (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) = N3.frac (651205244322969687649) (1153460758634959979288161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F01LogY ^ 2) = (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) := pow_two q11EdgeS000G017082F01LogY
  have hBridge8 : (q11EdgeS000G017082F01LogY ^ 2) = N3.frac (651205244322969687649) (1153460758634959979288161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F01LogH4 = N3.frac (12693929192183466499358612) (114192615104861037949527939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12688068344984559772169771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (651205244322969687649 : Int) * (1 : Int) * (12688068344984559772169771 : Int) = (651205244322969687649 : Int) * 1153460758634959979288161 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G017082F01LogY ^ 2) * q11EdgeS000G017082F01LogH5) = N3.frac (651205244322969687649) (12688068344984559772169771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12688068344984559772169771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114192615104861037949527939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12688068344984559772169771 + (651205244322969687649 : Int) * 9) * (114192615104861037949527939 : Int) = (12693929192183466499358612 : Int) * 9 * 12688068344984559772169771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082F01LogY ^ 2) * q11EdgeS000G017082F01LogH5)) = N3.frac (12693929192183466499358612) (114192615104861037949527939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114192615104861037949527939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114192615104861037949527939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12693929192183466499358612 : Int) * 114192615104861037949527939 = (12693929192183466499358612 : Int) * 114192615104861037949527939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082F01LogY ^ 2) * q11EdgeS000G017082F01LogH5)) = q11EdgeS000G017082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F01LogY ^ 2) 4 1 q11EdgeS000G017082F01LogH5 q11EdgeS000G017082F01LogH4 q11EdgeS000G017082F01LogH5_exact hBridge32
theorem q11EdgeS000G017082F01LogH3_exact : hsum (q11EdgeS000G017082F01LogY ^ 2) 3 3 = q11EdgeS000G017082F01LogH3 := by
  have hBridge1 : q11EdgeS000G017082F01LogY = N3.frac (-25518723407) (1073992904369) := rfl
  have hInt2 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25518723407 : Int) * (-25518723407 : Int) * (1153460758634959979288161 : Int) = (651205244322969687649 : Int) * 1073992904369 * 1073992904369 := rfl
  have hBridge6 : (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) = N3.frac (651205244322969687649) (1153460758634959979288161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F01LogY ^ 2) = (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) := pow_two q11EdgeS000G017082F01LogY
  have hBridge8 : (q11EdgeS000G017082F01LogY ^ 2) = N3.frac (651205244322969687649) (1153460758634959979288161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F01LogH3 = N3.frac (18824937846027157574365399793081430772080364101785) (131716700449363002839772767876700086763927201430179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F01LogH4 = N3.frac (12693929192183466499358612) (114192615104861037949527939) := rfl
  have hInt19 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114192615104861037949527939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131716700449363002839772767876700086763927201430179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (651205244322969687649 : Int) * (12693929192183466499358612 : Int) * (131716700449363002839772767876700086763927201430179 : Int) = (8266353261014311540718667838561234376478183188 : Int) * 1153460758634959979288161 * 114192615104861037949527939 := rfl
  have hBridge23 : ((q11EdgeS000G017082F01LogY ^ 2) * q11EdgeS000G017082F01LogH4) = N3.frac (8266353261014311540718667838561234376478183188) (131716700449363002839772767876700086763927201430179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131716700449363002839772767876700086763927201430179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131716700449363002839772767876700086763927201430179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131716700449363002839772767876700086763927201430179 + (8266353261014311540718667838561234376478183188 : Int) * 7) * (131716700449363002839772767876700086763927201430179 : Int) = (18824937846027157574365399793081430772080364101785 : Int) * 7 * 131716700449363002839772767876700086763927201430179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082F01LogY ^ 2) * q11EdgeS000G017082F01LogH4)) = N3.frac (18824937846027157574365399793081430772080364101785) (131716700449363002839772767876700086763927201430179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131716700449363002839772767876700086763927201430179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131716700449363002839772767876700086763927201430179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18824937846027157574365399793081430772080364101785 : Int) * 131716700449363002839772767876700086763927201430179 = (18824937846027157574365399793081430772080364101785 : Int) * 131716700449363002839772767876700086763927201430179 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082F01LogY ^ 2) * q11EdgeS000G017082F01LogH4)) = q11EdgeS000G017082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F01LogY ^ 2) 3 2 q11EdgeS000G017082F01LogH4 q11EdgeS000G017082F01LogH3 q11EdgeS000G017082F01LogH4_exact hBridge32
theorem q11EdgeS000G017082F01LogH2_exact : hsum (q11EdgeS000G017082F01LogY ^ 2) 2 4 = q11EdgeS000G017082F01LogH2 := by
  have hBridge1 : q11EdgeS000G017082F01LogY = N3.frac (-25518723407) (1073992904369) := rfl
  have hInt2 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25518723407 : Int) * (-25518723407 : Int) * (1153460758634959979288161 : Int) = (651205244322969687649 : Int) * 1073992904369 * 1073992904369 := rfl
  have hBridge6 : (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) = N3.frac (651205244322969687649) (1153460758634959979288161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F01LogY ^ 2) = (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) := pow_two q11EdgeS000G017082F01LogY
  have hBridge8 : (q11EdgeS000G017082F01LogY ^ 2) = N3.frac (651205244322969687649) (1153460758634959979288161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F01LogH2 = N3.frac (151991339716462957431327809838798358135950190167613083664619352567029578144) (759650226126080116309764441737622409672291795317560604476486270487814054095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F01LogH3 = N3.frac (18824937846027157574365399793081430772080364101785) (131716700449363002839772767876700086763927201430179) := rfl
  have hInt19 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131716700449363002839772767876700086763927201430179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151930045225216023261952888347524481934458359063512120895297254097562810819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (651205244322969687649 : Int) * (18824937846027157574365399793081430772080364101785 : Int) * (151930045225216023261952888347524481934458359063512120895297254097562810819 : Int) = (12258898249386833874984298254775240298366220820192553864419693893353465 : Int) * 1153460758634959979288161 * 131716700449363002839772767876700086763927201430179 := rfl
  have hBridge23 : ((q11EdgeS000G017082F01LogY ^ 2) * q11EdgeS000G017082F01LogH3) = N3.frac (12258898249386833874984298254775240298366220820192553864419693893353465) (151930045225216023261952888347524481934458359063512120895297254097562810819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151930045225216023261952888347524481934458359063512120895297254097562810819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (759650226126080116309764441737622409672291795317560604476486270487814054095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 151930045225216023261952888347524481934458359063512120895297254097562810819 + (12258898249386833874984298254775240298366220820192553864419693893353465 : Int) * 5) * (759650226126080116309764441737622409672291795317560604476486270487814054095 : Int) = (151991339716462957431327809838798358135950190167613083664619352567029578144 : Int) * 5 * 151930045225216023261952888347524481934458359063512120895297254097562810819 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082F01LogY ^ 2) * q11EdgeS000G017082F01LogH3)) = N3.frac (151991339716462957431327809838798358135950190167613083664619352567029578144) (759650226126080116309764441737622409672291795317560604476486270487814054095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (759650226126080116309764441737622409672291795317560604476486270487814054095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (759650226126080116309764441737622409672291795317560604476486270487814054095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151991339716462957431327809838798358135950190167613083664619352567029578144 : Int) * 759650226126080116309764441737622409672291795317560604476486270487814054095 = (151991339716462957431327809838798358135950190167613083664619352567029578144 : Int) * 759650226126080116309764441737622409672291795317560604476486270487814054095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082F01LogY ^ 2) * q11EdgeS000G017082F01LogH3)) = q11EdgeS000G017082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F01LogY ^ 2) 2 3 q11EdgeS000G017082F01LogH3 q11EdgeS000G017082F01LogH2 q11EdgeS000G017082F01LogH3_exact hBridge32
theorem q11EdgeS000G017082F01LogH1_exact : hsum (q11EdgeS000G017082F01LogY ^ 2) 1 5 = q11EdgeS000G017082F01LogH1 := by
  have hBridge1 : q11EdgeS000G017082F01LogY = N3.frac (-25518723407) (1073992904369) := rfl
  have hInt2 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25518723407 : Int) * (-25518723407 : Int) * (1153460758634959979288161 : Int) = (651205244322969687649 : Int) * 1073992904369 * 1073992904369 := rfl
  have hBridge6 : (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) = N3.frac (651205244322969687649) (1153460758634959979288161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F01LogY ^ 2) = (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) := pow_two q11EdgeS000G017082F01LogY
  have hBridge8 : (q11EdgeS000G017082F01LogY ^ 2) = N3.frac (651205244322969687649) (1153460758634959979288161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F01LogH1 = N3.frac (292174552932384123538075177390303982209918920095254312743399634512771795088945266651026595132833221) (876226726124607266374651706583207741594993705875177111980673902513587638248751195744105049647069295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F01LogH2 = N3.frac (151991339716462957431327809838798358135950190167613083664619352567029578144) (759650226126080116309764441737622409672291795317560604476486270487814054095) := rfl
  have hInt19 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (759650226126080116309764441737622409672291795317560604476486270487814054095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (876226726124607266374651706583207741594993705875177111980673902513587638248751195744105049647069295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (651205244322969687649 : Int) * (151991339716462957431327809838798358135950190167613083664619352567029578144 : Int) * (876226726124607266374651706583207741594993705875177111980673902513587638248751195744105049647069295 : Int) = (98977557515034746524608529234735011587684803528608749841667008242582339361534736324911917143456 : Int) * 1153460758634959979288161 * 759650226126080116309764441737622409672291795317560604476486270487814054095 := rfl
  have hBridge23 : ((q11EdgeS000G017082F01LogY ^ 2) * q11EdgeS000G017082F01LogH2) = N3.frac (98977557515034746524608529234735011587684803528608749841667008242582339361534736324911917143456) (876226726124607266374651706583207741594993705875177111980673902513587638248751195744105049647069295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (876226726124607266374651706583207741594993705875177111980673902513587638248751195744105049647069295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (876226726124607266374651706583207741594993705875177111980673902513587638248751195744105049647069295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 876226726124607266374651706583207741594993705875177111980673902513587638248751195744105049647069295 + (98977557515034746524608529234735011587684803528608749841667008242582339361534736324911917143456 : Int) * 3) * (876226726124607266374651706583207741594993705875177111980673902513587638248751195744105049647069295 : Int) = (292174552932384123538075177390303982209918920095254312743399634512771795088945266651026595132833221 : Int) * 3 * 876226726124607266374651706583207741594993705875177111980673902513587638248751195744105049647069295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082F01LogY ^ 2) * q11EdgeS000G017082F01LogH2)) = N3.frac (292174552932384123538075177390303982209918920095254312743399634512771795088945266651026595132833221) (876226726124607266374651706583207741594993705875177111980673902513587638248751195744105049647069295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (876226726124607266374651706583207741594993705875177111980673902513587638248751195744105049647069295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (876226726124607266374651706583207741594993705875177111980673902513587638248751195744105049647069295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (292174552932384123538075177390303982209918920095254312743399634512771795088945266651026595132833221 : Int) * 876226726124607266374651706583207741594993705875177111980673902513587638248751195744105049647069295 = (292174552932384123538075177390303982209918920095254312743399634512771795088945266651026595132833221 : Int) * 876226726124607266374651706583207741594993705875177111980673902513587638248751195744105049647069295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082F01LogY ^ 2) * q11EdgeS000G017082F01LogH2)) = q11EdgeS000G017082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F01LogY ^ 2) 1 4 q11EdgeS000G017082F01LogH2 q11EdgeS000G017082F01LogH1 q11EdgeS000G017082F01LogH2_exact hBridge32
theorem q11EdgeS000G017082F01LogH0_exact : hsum (q11EdgeS000G017082F01LogY ^ 2) 0 6 = q11EdgeS000G017082F01LogH0 := by
  have hBridge1 : q11EdgeS000G017082F01LogY = N3.frac (-25518723407) (1073992904369) := rfl
  have hInt2 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25518723407 : Int) * (-25518723407 : Int) * (1153460758634959979288161 : Int) = (651205244322969687649 : Int) * 1073992904369 * 1073992904369 := rfl
  have hBridge6 : (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) = N3.frac (651205244322969687649) (1153460758634959979288161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F01LogY ^ 2) = (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) := pow_two q11EdgeS000G017082F01LogY
  have hBridge8 : (q11EdgeS000G017082F01LogY ^ 2) = N3.frac (651205244322969687649) (1153460758634959979288161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F01LogH0 = N3.frac (1010883409853044091439397317035328374878572937414205545937213515410463520143355158486739588570513511449547596229144720703924) (1010693144251916803796627420328749599921803328760529200982868617867367163825172973215706368048836406503739742176093940116495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F01LogH1 = N3.frac (292174552932384123538075177390303982209918920095254312743399634512771795088945266651026595132833221) (876226726124607266374651706583207741594993705875177111980673902513587638248751195744105049647069295) := rfl
  have hInt19 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (876226726124607266374651706583207741594993705875177111980673902513587638248751195744105049647069295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1010693144251916803796627420328749599921803328760529200982868617867367163825172973215706368048836406503739742176093940116495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (651205244322969687649 : Int) * (292174552932384123538075177390303982209918920095254312743399634512771795088945266651026595132833221 : Int) * (1010693144251916803796627420328749599921803328760529200982868617867367163825172973215706368048836406503739742176093940116495 : Int) = (190265601127287642769896706578774956769608653676344954344897543096356318182185271033220521677104945807854053050780587429 : Int) * 1153460758634959979288161 * 876226726124607266374651706583207741594993705875177111980673902513587638248751195744105049647069295 := rfl
  have hBridge23 : ((q11EdgeS000G017082F01LogY ^ 2) * q11EdgeS000G017082F01LogH1) = N3.frac (190265601127287642769896706578774956769608653676344954344897543096356318182185271033220521677104945807854053050780587429) (1010693144251916803796627420328749599921803328760529200982868617867367163825172973215706368048836406503739742176093940116495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1010693144251916803796627420328749599921803328760529200982868617867367163825172973215706368048836406503739742176093940116495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1010693144251916803796627420328749599921803328760529200982868617867367163825172973215706368048836406503739742176093940116495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1010693144251916803796627420328749599921803328760529200982868617867367163825172973215706368048836406503739742176093940116495 + (190265601127287642769896706578774956769608653676344954344897543096356318182185271033220521677104945807854053050780587429 : Int) * 1) * (1010693144251916803796627420328749599921803328760529200982868617867367163825172973215706368048836406503739742176093940116495 : Int) = (1010883409853044091439397317035328374878572937414205545937213515410463520143355158486739588570513511449547596229144720703924 : Int) * 1 * 1010693144251916803796627420328749599921803328760529200982868617867367163825172973215706368048836406503739742176093940116495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082F01LogY ^ 2) * q11EdgeS000G017082F01LogH1)) = N3.frac (1010883409853044091439397317035328374878572937414205545937213515410463520143355158486739588570513511449547596229144720703924) (1010693144251916803796627420328749599921803328760529200982868617867367163825172973215706368048836406503739742176093940116495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1010693144251916803796627420328749599921803328760529200982868617867367163825172973215706368048836406503739742176093940116495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1010693144251916803796627420328749599921803328760529200982868617867367163825172973215706368048836406503739742176093940116495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1010883409853044091439397317035328374878572937414205545937213515410463520143355158486739588570513511449547596229144720703924 : Int) * 1010693144251916803796627420328749599921803328760529200982868617867367163825172973215706368048836406503739742176093940116495 = (1010883409853044091439397317035328374878572937414205545937213515410463520143355158486739588570513511449547596229144720703924 : Int) * 1010693144251916803796627420328749599921803328760529200982868617867367163825172973215706368048836406503739742176093940116495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082F01LogY ^ 2) * q11EdgeS000G017082F01LogH1)) = q11EdgeS000G017082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F01LogY ^ 2) 0 5 q11EdgeS000G017082F01LogH1 q11EdgeS000G017082F01LogH0 q11EdgeS000G017082F01LogH1_exact hBridge32
theorem q11EdgeS000G017082F01LogP0_exact : (q11EdgeS000G017082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G017082F01LogP0 := by
  have hBridge1 : q11EdgeS000G017082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G017082F01LogP1_exact : (q11EdgeS000G017082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G017082F01LogP1 := by
  have hBridge1 : q11EdgeS000G017082F01LogP1 = N3.frac (651205244322969687649) (1153460758634959979288161) := rfl
  have hBridge2 : q11EdgeS000G017082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082F01LogY = N3.frac (-25518723407) (1073992904369) := rfl
  have hInt4 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25518723407 : Int) * (-25518723407 : Int) * (1153460758634959979288161 : Int) = (651205244322969687649 : Int) * 1073992904369 * 1073992904369 := rfl
  have hBridge8 : (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) = N3.frac (651205244322969687649) (1153460758634959979288161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F01LogY ^ 2) = (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) := pow_two q11EdgeS000G017082F01LogY
  have hBridge10 : (q11EdgeS000G017082F01LogY ^ 2) = N3.frac (651205244322969687649) (1153460758634959979288161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (651205244322969687649 : Int) * (1153460758634959979288161 : Int) = (651205244322969687649 : Int) * 1 * 1153460758634959979288161 := rfl
  have hBridge15 : (q11EdgeS000G017082F01LogP0 * (q11EdgeS000G017082F01LogY ^ 2)) = N3.frac (651205244322969687649) (1153460758634959979288161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (651205244322969687649 : Int) * 1153460758634959979288161 = (651205244322969687649 : Int) * 1153460758634959979288161 := rfl
  have hBridge19 : (q11EdgeS000G017082F01LogP0 * (q11EdgeS000G017082F01LogY ^ 2)) = q11EdgeS000G017082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F01LogY ^ 2) 0 q11EdgeS000G017082F01LogP0 q11EdgeS000G017082F01LogP1 q11EdgeS000G017082F01LogP0_exact hBridge19
theorem q11EdgeS000G017082F01LogP2_exact : (q11EdgeS000G017082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G017082F01LogP2 := by
  have hBridge1 : q11EdgeS000G017082F01LogP2 = N3.frac (424068270233738644604451081852092623147201) (1330471721710737402421947150269697846100274761921) := rfl
  have hBridge2 : q11EdgeS000G017082F01LogP1 = N3.frac (651205244322969687649) (1153460758634959979288161) := rfl
  have hBridge3 : q11EdgeS000G017082F01LogY = N3.frac (-25518723407) (1073992904369) := rfl
  have hInt4 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25518723407 : Int) * (-25518723407 : Int) * (1153460758634959979288161 : Int) = (651205244322969687649 : Int) * 1073992904369 * 1073992904369 := rfl
  have hBridge8 : (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) = N3.frac (651205244322969687649) (1153460758634959979288161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F01LogY ^ 2) = (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) := pow_two q11EdgeS000G017082F01LogY
  have hBridge10 : (q11EdgeS000G017082F01LogY ^ 2) = N3.frac (651205244322969687649) (1153460758634959979288161) := hBridge9.trans hBridge8
  have hInt11 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1330471721710737402421947150269697846100274761921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (651205244322969687649 : Int) * (651205244322969687649 : Int) * (1330471721710737402421947150269697846100274761921 : Int) = (424068270233738644604451081852092623147201 : Int) * 1153460758634959979288161 * 1153460758634959979288161 := rfl
  have hBridge15 : (q11EdgeS000G017082F01LogP1 * (q11EdgeS000G017082F01LogY ^ 2)) = N3.frac (424068270233738644604451081852092623147201) (1330471721710737402421947150269697846100274761921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1330471721710737402421947150269697846100274761921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1330471721710737402421947150269697846100274761921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (424068270233738644604451081852092623147201 : Int) * 1330471721710737402421947150269697846100274761921 = (424068270233738644604451081852092623147201 : Int) * 1330471721710737402421947150269697846100274761921 := rfl
  have hBridge19 : (q11EdgeS000G017082F01LogP1 * (q11EdgeS000G017082F01LogY ^ 2)) = q11EdgeS000G017082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F01LogY ^ 2) 1 q11EdgeS000G017082F01LogP1 q11EdgeS000G017082F01LogP2 q11EdgeS000G017082F01LogP1_exact hBridge19
theorem q11EdgeS000G017082F01LogP3_exact : (q11EdgeS000G017082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G017082F01LogP3 := by
  have hBridge1 : q11EdgeS000G017082F01LogP3 = N3.frac (276155481527180907871113144512956133628043562036912574318620449) (1534646921466828517797503922702267494287458172358708291871689435328917281) := rfl
  have hBridge2 : q11EdgeS000G017082F01LogP2 = N3.frac (424068270233738644604451081852092623147201) (1330471721710737402421947150269697846100274761921) := rfl
  have hBridge3 : q11EdgeS000G017082F01LogY = N3.frac (-25518723407) (1073992904369) := rfl
  have hInt4 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25518723407 : Int) * (-25518723407 : Int) * (1153460758634959979288161 : Int) = (651205244322969687649 : Int) * 1073992904369 * 1073992904369 := rfl
  have hBridge8 : (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) = N3.frac (651205244322969687649) (1153460758634959979288161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F01LogY ^ 2) = (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) := pow_two q11EdgeS000G017082F01LogY
  have hBridge10 : (q11EdgeS000G017082F01LogY ^ 2) = N3.frac (651205244322969687649) (1153460758634959979288161) := hBridge9.trans hBridge8
  have hInt11 : (1330471721710737402421947150269697846100274761921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1534646921466828517797503922702267494287458172358708291871689435328917281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (424068270233738644604451081852092623147201 : Int) * (651205244322969687649 : Int) * (1534646921466828517797503922702267494287458172358708291871689435328917281 : Int) = (276155481527180907871113144512956133628043562036912574318620449 : Int) * 1330471721710737402421947150269697846100274761921 * 1153460758634959979288161 := rfl
  have hBridge15 : (q11EdgeS000G017082F01LogP2 * (q11EdgeS000G017082F01LogY ^ 2)) = N3.frac (276155481527180907871113144512956133628043562036912574318620449) (1534646921466828517797503922702267494287458172358708291871689435328917281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1534646921466828517797503922702267494287458172358708291871689435328917281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1534646921466828517797503922702267494287458172358708291871689435328917281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (276155481527180907871113144512956133628043562036912574318620449 : Int) * 1534646921466828517797503922702267494287458172358708291871689435328917281 = (276155481527180907871113144512956133628043562036912574318620449 : Int) * 1534646921466828517797503922702267494287458172358708291871689435328917281 := rfl
  have hBridge19 : (q11EdgeS000G017082F01LogP2 * (q11EdgeS000G017082F01LogY ^ 2)) = q11EdgeS000G017082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F01LogY ^ 2) 2 q11EdgeS000G017082F01LogP2 q11EdgeS000G017082F01LogP3 q11EdgeS000G017082F01LogP2_exact hBridge19
theorem q11EdgeS000G017082F01LogP4_exact : (q11EdgeS000G017082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G017082F01LogP4 := by
  have hBridge1 : q11EdgeS000G017082F01LogP4 = N3.frac (179833897819035185353742563142816517993834353770364724343852371570439901418114134401) (1770155002271933871463942841582237861808068092677125478748836166694116440906568072210313231610241) := rfl
  have hBridge2 : q11EdgeS000G017082F01LogP3 = N3.frac (276155481527180907871113144512956133628043562036912574318620449) (1534646921466828517797503922702267494287458172358708291871689435328917281) := rfl
  have hBridge3 : q11EdgeS000G017082F01LogY = N3.frac (-25518723407) (1073992904369) := rfl
  have hInt4 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25518723407 : Int) * (-25518723407 : Int) * (1153460758634959979288161 : Int) = (651205244322969687649 : Int) * 1073992904369 * 1073992904369 := rfl
  have hBridge8 : (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) = N3.frac (651205244322969687649) (1153460758634959979288161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F01LogY ^ 2) = (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) := pow_two q11EdgeS000G017082F01LogY
  have hBridge10 : (q11EdgeS000G017082F01LogY ^ 2) = N3.frac (651205244322969687649) (1153460758634959979288161) := hBridge9.trans hBridge8
  have hInt11 : (1534646921466828517797503922702267494287458172358708291871689435328917281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1770155002271933871463942841582237861808068092677125478748836166694116440906568072210313231610241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (276155481527180907871113144512956133628043562036912574318620449 : Int) * (651205244322969687649 : Int) * (1770155002271933871463942841582237861808068092677125478748836166694116440906568072210313231610241 : Int) = (179833897819035185353742563142816517993834353770364724343852371570439901418114134401 : Int) * 1534646921466828517797503922702267494287458172358708291871689435328917281 * 1153460758634959979288161 := rfl
  have hBridge15 : (q11EdgeS000G017082F01LogP3 * (q11EdgeS000G017082F01LogY ^ 2)) = N3.frac (179833897819035185353742563142816517993834353770364724343852371570439901418114134401) (1770155002271933871463942841582237861808068092677125478748836166694116440906568072210313231610241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1770155002271933871463942841582237861808068092677125478748836166694116440906568072210313231610241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1770155002271933871463942841582237861808068092677125478748836166694116440906568072210313231610241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179833897819035185353742563142816517993834353770364724343852371570439901418114134401 : Int) * 1770155002271933871463942841582237861808068092677125478748836166694116440906568072210313231610241 = (179833897819035185353742563142816517993834353770364724343852371570439901418114134401 : Int) * 1770155002271933871463942841582237861808068092677125478748836166694116440906568072210313231610241 := rfl
  have hBridge19 : (q11EdgeS000G017082F01LogP3 * (q11EdgeS000G017082F01LogY ^ 2)) = q11EdgeS000G017082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F01LogY ^ 2) 3 q11EdgeS000G017082F01LogP3 q11EdgeS000G017082F01LogP4 q11EdgeS000G017082F01LogP3_exact hBridge19
theorem q11EdgeS000G017082F01LogP5_exact : (q11EdgeS000G017082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G017082F01LogP5 := by
  have hBridge1 : q11EdgeS000G017082F01LogP5 = N3.frac (117108777366796773530185128284842292638797401437199149630391584022648966109791823474986672982122975713249) (2041804331822054149084095798643938585700612785374806466632057813873469017828632269122639127371386679805534832678977656801) := rfl
  have hBridge2 : q11EdgeS000G017082F01LogP4 = N3.frac (179833897819035185353742563142816517993834353770364724343852371570439901418114134401) (1770155002271933871463942841582237861808068092677125478748836166694116440906568072210313231610241) := rfl
  have hBridge3 : q11EdgeS000G017082F01LogY = N3.frac (-25518723407) (1073992904369) := rfl
  have hInt4 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25518723407 : Int) * (-25518723407 : Int) * (1153460758634959979288161 : Int) = (651205244322969687649 : Int) * 1073992904369 * 1073992904369 := rfl
  have hBridge8 : (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) = N3.frac (651205244322969687649) (1153460758634959979288161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F01LogY ^ 2) = (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) := pow_two q11EdgeS000G017082F01LogY
  have hBridge10 : (q11EdgeS000G017082F01LogY ^ 2) = N3.frac (651205244322969687649) (1153460758634959979288161) := hBridge9.trans hBridge8
  have hInt11 : (1770155002271933871463942841582237861808068092677125478748836166694116440906568072210313231610241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2041804331822054149084095798643938585700612785374806466632057813873469017828632269122639127371386679805534832678977656801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (179833897819035185353742563142816517993834353770364724343852371570439901418114134401 : Int) * (651205244322969687649 : Int) * (2041804331822054149084095798643938585700612785374806466632057813873469017828632269122639127371386679805534832678977656801 : Int) = (117108777366796773530185128284842292638797401437199149630391584022648966109791823474986672982122975713249 : Int) * 1770155002271933871463942841582237861808068092677125478748836166694116440906568072210313231610241 * 1153460758634959979288161 := rfl
  have hBridge15 : (q11EdgeS000G017082F01LogP4 * (q11EdgeS000G017082F01LogY ^ 2)) = N3.frac (117108777366796773530185128284842292638797401437199149630391584022648966109791823474986672982122975713249) (2041804331822054149084095798643938585700612785374806466632057813873469017828632269122639127371386679805534832678977656801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2041804331822054149084095798643938585700612785374806466632057813873469017828632269122639127371386679805534832678977656801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2041804331822054149084095798643938585700612785374806466632057813873469017828632269122639127371386679805534832678977656801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117108777366796773530185128284842292638797401437199149630391584022648966109791823474986672982122975713249 : Int) * 2041804331822054149084095798643938585700612785374806466632057813873469017828632269122639127371386679805534832678977656801 = (117108777366796773530185128284842292638797401437199149630391584022648966109791823474986672982122975713249 : Int) * 2041804331822054149084095798643938585700612785374806466632057813873469017828632269122639127371386679805534832678977656801 := rfl
  have hBridge19 : (q11EdgeS000G017082F01LogP4 * (q11EdgeS000G017082F01LogY ^ 2)) = q11EdgeS000G017082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F01LogY ^ 2) 4 q11EdgeS000G017082F01LogP4 q11EdgeS000G017082F01LogP5 q11EdgeS000G017082F01LogP4_exact hBridge19
theorem q11EdgeS000G017082F01LogP6_exact : (q11EdgeS000G017082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G017082F01LogP6 := by
  have hBridge1 : q11EdgeS000G017082F01LogP6 = N3.frac (76261849977509155652247582480606908634667976024254671632816734334551605191227990721285876144202191574826353904770442520961601) (2355141173567614136163795057949928056362842386769702362387508015118459725849173899166670999665608019242558325689965017159800204781439047740432961) := rfl
  have hBridge2 : q11EdgeS000G017082F01LogP5 = N3.frac (117108777366796773530185128284842292638797401437199149630391584022648966109791823474986672982122975713249) (2041804331822054149084095798643938585700612785374806466632057813873469017828632269122639127371386679805534832678977656801) := rfl
  have hBridge3 : q11EdgeS000G017082F01LogY = N3.frac (-25518723407) (1073992904369) := rfl
  have hInt4 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25518723407 : Int) * (-25518723407 : Int) * (1153460758634959979288161 : Int) = (651205244322969687649 : Int) * 1073992904369 * 1073992904369 := rfl
  have hBridge8 : (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) = N3.frac (651205244322969687649) (1153460758634959979288161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F01LogY ^ 2) = (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) := pow_two q11EdgeS000G017082F01LogY
  have hBridge10 : (q11EdgeS000G017082F01LogY ^ 2) = N3.frac (651205244322969687649) (1153460758634959979288161) := hBridge9.trans hBridge8
  have hInt11 : (2041804331822054149084095798643938585700612785374806466632057813873469017828632269122639127371386679805534832678977656801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2355141173567614136163795057949928056362842386769702362387508015118459725849173899166670999665608019242558325689965017159800204781439047740432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117108777366796773530185128284842292638797401437199149630391584022648966109791823474986672982122975713249 : Int) * (651205244322969687649 : Int) * (2355141173567614136163795057949928056362842386769702362387508015118459725849173899166670999665608019242558325689965017159800204781439047740432961 : Int) = (76261849977509155652247582480606908634667976024254671632816734334551605191227990721285876144202191574826353904770442520961601 : Int) * 2041804331822054149084095798643938585700612785374806466632057813873469017828632269122639127371386679805534832678977656801 * 1153460758634959979288161 := rfl
  have hBridge15 : (q11EdgeS000G017082F01LogP5 * (q11EdgeS000G017082F01LogY ^ 2)) = N3.frac (76261849977509155652247582480606908634667976024254671632816734334551605191227990721285876144202191574826353904770442520961601) (2355141173567614136163795057949928056362842386769702362387508015118459725849173899166670999665608019242558325689965017159800204781439047740432961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2355141173567614136163795057949928056362842386769702362387508015118459725849173899166670999665608019242558325689965017159800204781439047740432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2355141173567614136163795057949928056362842386769702362387508015118459725849173899166670999665608019242558325689965017159800204781439047740432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76261849977509155652247582480606908634667976024254671632816734334551605191227990721285876144202191574826353904770442520961601 : Int) * 2355141173567614136163795057949928056362842386769702362387508015118459725849173899166670999665608019242558325689965017159800204781439047740432961 = (76261849977509155652247582480606908634667976024254671632816734334551605191227990721285876144202191574826353904770442520961601 : Int) * 2355141173567614136163795057949928056362842386769702362387508015118459725849173899166670999665608019242558325689965017159800204781439047740432961 := rfl
  have hBridge19 : (q11EdgeS000G017082F01LogP5 * (q11EdgeS000G017082F01LogY ^ 2)) = q11EdgeS000G017082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F01LogY ^ 2) 5 q11EdgeS000G017082F01LogP5 q11EdgeS000G017082F01LogP6 q11EdgeS000G017082F01LogP5_exact hBridge19
def q11EdgeS000G017082F01LogPositive : QI := ⟨((2996233575387 : Rat) / 1099511627776), ((2996233575389 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G017082F01LogPositive_exact : logPos q11EdgeS000G017082F01LogArgument q11EdgeS000G017082F01LogK = q11EdgeS000G017082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G017082F01LogArgument q11EdgeS000G017082F01LogK q11EdgeS000G017082F01LogDown q11EdgeS000G017082F01LogUp q11EdgeS000G017082F01LogY q11EdgeS000G017082F01LogH0 q11EdgeS000G017082F01LogP6 q11EdgeS000G017082F01LogPositive
    q11EdgeS000G017082F01LogDown_exact q11EdgeS000G017082F01LogUp_exact q11EdgeS000G017082F01LogY_exact q11EdgeS000G017082F01LogH0_exact q11EdgeS000G017082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F01LogDown = N3.frac (524237090481) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G017082F01LogUp = N3.frac (1048474180963) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G017082F01LogY = N3.frac (-25518723407) (1073992904369) := rfl
  have hBridge7 : q11EdgeS000G017082F01LogH0 = N3.frac (1010883409853044091439397317035328374878572937414205545937213515410463520143355158486739588570513511449547596229144720703924) (1010693144251916803796627420328749599921803328760529200982868617867367163825172973215706368048836406503739742176093940116495) := rfl
  have hBridge8 : q11EdgeS000G017082F01LogP6 = N3.frac (76261849977509155652247582480606908634667976024254671632816734334551605191227990721285876144202191574826353904770442520961601) (2355141173567614136163795057949928056362842386769702362387508015118459725849173899166670999665608019242558325689965017159800204781439047740432961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (524237090481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524237090480 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G017082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1073992904369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073992904368 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25518723407 : Int) * 1 < (0 : Int) * 1073992904369 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25518723406 rfl
  have hBridge16 : q11EdgeS000G017082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G017082F01LogY) = N3.frac (25518723407) (1073992904369) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25518723407) (1073992904369))
  have hInt18 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1010693144251916803796627420328749599921803328760529200982868617867367163825172973215706368048836406503739742176093940116495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1085477265420952805904895409165857935610164332343532905453025996316518467103899753257739527748658275851896566559794374985495227254466655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25518723407 : Int) * (1010883409853044091439397317035328374878572937414205545937213515410463520143355158486739588570513511449547596229144720703924 : Int) * (1085477265420952805904895409165857935610164332343532905453025996316518467103899753257739527748658275851896566559794374985495227254466655 : Int) = (-25796454132764850686417596636202434045945110000748633119417184288061750644201853278389756237967912814637332743453260319817702895549068 : Int) * 1073992904369 * 1010693144251916803796627420328749599921803328760529200982868617867367163825172973215706368048836406503739742176093940116495 := rfl
  have hBridge22 : (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogH0) = N3.frac (-25796454132764850686417596636202434045945110000748633119417184288061750644201853278389756237967912814637332743453260319817702895549068) (1085477265420952805904895409165857935610164332343532905453025996316518467103899753257739527748658275851896566559794374985495227254466655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1085477265420952805904895409165857935610164332343532905453025996316518467103899753257739527748658275851896566559794374985495227254466655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1085477265420952805904895409165857935610164332343532905453025996316518467103899753257739527748658275851896566559794374985495227254466655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-25796454132764850686417596636202434045945110000748633119417184288061750644201853278389756237967912814637332743453260319817702895549068 : Int) * (1085477265420952805904895409165857935610164332343532905453025996316518467103899753257739527748658275851896566559794374985495227254466655 : Int) = (-51592908265529701372835193272404868091890220001497266238834368576123501288403706556779512475935825629274665486906520639635405791098136 : Int) * 1 * 1085477265420952805904895409165857935610164332343532905453025996316518467103899753257739527748658275851896566559794374985495227254466655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogH0)) = N3.frac (-51592908265529701372835193272404868091890220001497266238834368576123501288403706556779512475935825629274665486906520639635405791098136) (1085477265420952805904895409165857935610164332343532905453025996316518467103899753257739527748658275851896566559794374985495227254466655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2355141173567614136163795057949928056362842386769702362387508015118459725849173899166670999665608019242558325689965017159800204781439047740432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2529404909198897039496455290192931896227728225458972660114240278201340922550509780805361335735950984388612455697647354617460745324978683746093242617928506609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25518723407 : Int) * (76261849977509155652247582480606908634667976024254671632816734334551605191227990721285876144202191574826353904770442520961601 : Int) * (2529404909198897039496455290192931896227728225458972660114240278201340922550509780805361335735950984388612455697647354617460745324978683746093242617928506609 : Int) = (1946105056082185313899816735207026642941412091443462488725459307804422616242812437892856700699555373481219469350131340521410895586894607 : Int) * 1073992904369 * 2355141173567614136163795057949928056362842386769702362387508015118459725849173899166670999665608019242558325689965017159800204781439047740432961 := rfl
  have hBridge32 : ((-q11EdgeS000G017082F01LogY) * q11EdgeS000G017082F01LogP6) = N3.frac (1946105056082185313899816735207026642941412091443462488725459307804422616242812437892856700699555373481219469350131340521410895586894607) (2529404909198897039496455290192931896227728225458972660114240278201340922550509780805361335735950984388612455697647354617460745324978683746093242617928506609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1073992904369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25518723407 : Int) * (-25518723407 : Int) * (1153460758634959979288161 : Int) = (651205244322969687649 : Int) * 1073992904369 * 1073992904369 := rfl
  have hBridge37 : (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) = N3.frac (651205244322969687649) (1153460758634959979288161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G017082F01LogY ^ 2) = (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogY) := pow_two q11EdgeS000G017082F01LogY
  have hBridge39 : (q11EdgeS000G017082F01LogY ^ 2) = N3.frac (651205244322969687649) (1153460758634959979288161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1153460758634959979288161 - (651205244322969687649 : Int) * 1) * (1153460758634959979288161 : Int) = (1152809553390637009600512 : Int) * 1 * 1153460758634959979288161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G017082F01LogY ^ 2)) = N3.frac (1152809553390637009600512) (1153460758634959979288161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2529404909198897039496455290192931896227728225458972660114240278201340922550509780805361335735950984388612455697647354617460745324978683746093242617928506609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1153460758634959979288161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2527976892051754654470102001603147236537775367798320154728050140473848076561675186853782683515758115522617428338010871688090383216502293886272850320139747328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1152809553390637009600512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1946105056082185313899816735207026642941412091443462488725459307804422616242812437892856700699555373481219469350131340521410895586894607 : Int) * 1153460758634959979288161 * (2527976892051754654470102001603147236537775367798320154728050140473848076561675186853782683515758115522617428338010871688090383216502293886272850320139747328 : Int) = (1946105056082185313899816735207026642941412091443462488725459307804422616242812437892856700699555373481219469350131340521410895586894607 : Int) * 2529404909198897039496455290192931896227728225458972660114240278201340922550509780805361335735950984388612455697647354617460745324978683746093242617928506609 * (1152809553390637009600512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G017082F01LogY) * q11EdgeS000G017082F01LogP6) / ((1 : Rat) - (q11EdgeS000G017082F01LogY ^ 2))) = N3.frac (1946105056082185313899816735207026642941412091443462488725459307804422616242812437892856700699555373481219469350131340521410895586894607) (2527976892051754654470102001603147236537775367798320154728050140473848076561675186853782683515758115522617428338010871688090383216502293886272850320139747328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2527976892051754654470102001603147236537775367798320154728050140473848076561675186853782683515758115522617428338010871688090383216502293886272850320139747328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1263988446025877327235051000801573618268887683899160077364025070236924038280837593426891341757879057761308714169005435844045191608251146943136425160069873664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1946105056082185313899816735207026642941412091443462488725459307804422616242812437892856700699555373481219469350131340521410895586894607 : Int) * (1263988446025877327235051000801573618268887683899160077364025070236924038280837593426891341757879057761308714169005435844045191608251146943136425160069873664 : Int) = (1946105056082185313899816735207026642941412091443462488725459307804422616242812437892856700699555373481219469350131340521410895586894607 : Int) * 1 * 2527976892051754654470102001603147236537775367798320154728050140473848076561675186853782683515758115522617428338010871688090383216502293886272850320139747328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G017082F01LogY) * q11EdgeS000G017082F01LogP6) / ((1 : Rat) - (q11EdgeS000G017082F01LogY ^ 2)))) = N3.frac (1946105056082185313899816735207026642941412091443462488725459307804422616242812437892856700699555373481219469350131340521410895586894607) (1263988446025877327235051000801573618268887683899160077364025070236924038280837593426891341757879057761308714169005435844045191608251146943136425160069873664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G017082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G017082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G017082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G017082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1048474180963 : Int) * 549755813888 - (524237090481 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G017082F01LogUp - q11EdgeS000G017082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048474180962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (524237090481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1048474180962 : Int) = (1 : Int) * 1099511627776 * (524237090481 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G017082F01LogUp - q11EdgeS000G017082F01LogDown) / q11EdgeS000G017082F01LogDown) = N3.frac (1) (1048474180962) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1085477265420952805904895409165857935610164332343532905453025996316518467103899753257739527748658275851896566559794374985495227254466655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1263988446025877327235051000801573618268887683899160077364025070236924038280837593426891341757879057761308714169005435844045191608251146943136425160069873664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7724373836824805888658645004898505444976535846050422695002375429225646900605118626497669310742594241874664364366144330158053948717090342430278153755982561280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-51592908265529701372835193272404868091890220001497266238834368576123501288403706556779512475935825629274665486906520639635405791098136 : Int) * 1263988446025877327235051000801573618268887683899160077364025070236924038280837593426891341757879057761308714169005435844045191608251146943136425160069873664 - (1946105056082185313899816735207026642941412091443462488725459307804422616242812437892856700699555373481219469350131340521410895586894607 : Int) * 1085477265420952805904895409165857935610164332343532905453025996316518467103899753257739527748658275851896566559794374985495227254466655) * (7724373836824805888658645004898505444976535846050422695002375429225646900605118626497669310742594241874664364366144330158053948717090342430278153755982561280 : Int) = (-367140725529070368834619323320051434947345145084608666946658549682476985108106070705464713620850683776460080022175098251095390825945888021567878157840577201 : Int) * 1085477265420952805904895409165857935610164332343532905453025996316518467103899753257739527748658275851896566559794374985495227254466655 * 1263988446025877327235051000801573618268887683899160077364025070236924038280837593426891341757879057761308714169005435844045191608251146943136425160069873664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082F01LogY) * q11EdgeS000G017082F01LogP6) / ((1 : Rat) - (q11EdgeS000G017082F01LogY ^ 2))))) = N3.frac (-367140725529070368834619323320051434947345145084608666946658549682476985108106070705464713620850683776460080022175098251095390825945888021567878157840577201) (7724373836824805888658645004898505444976535846050422695002375429225646900605118626497669310742594241874664364366144330158053948717090342430278153755982561280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G017082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7724373836824805888658645004898505444976535846050422695002375429225646900605118626497669310742594241874664364366144330158053948717090342430278153755982561280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (736653693850021923890938282480097336290029129605333585262525122568669023571502554559485369753131317317453800617803986564450640556057962649371924758528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-367140725529070368834619323320051434947345145084608666946658549682476985108106070705464713620850683776460080022175098251095390825945888021567878157840577201 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 7724373836824805888658645004898505444976535846050422695002375429225646900605118626497669310742594241874664364366144330158053948717090342430278153755982561280) * (736653693850021923890938282480097336290029129605333585262525122568669023571502554559485369753131317317453800617803986564450640556057962649371924758528000000000000000000000 : Int) = (2007424455720464195890779243119202043542156148397773015874377364343708654716836849333681783583369343158208294833806278609197432389931121629470627342289032262584055477442079 : Int) * 7724373836824805888658645004898505444976535846050422695002375429225646900605118626497669310742594241874664364366144330158053948717090342430278153755982561280 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082F01LogY) * q11EdgeS000G017082F01LogP6) / ((1 : Rat) - (q11EdgeS000G017082F01LogY ^ 2))))) + ((q11EdgeS000G017082F01LogK : Rat) * L2.lo)) = N3.frac (2007424455720464195890779243119202043542156148397773015874377364343708654716836849333681783583369343158208294833806278609197432389931121629470627342289032262584055477442079) (736653693850021923890938282480097336290029129605333585262525122568669023571502554559485369753131317317453800617803986564450640556057962649371924758528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1085477265420952805904895409165857935610164332343532905453025996316518467103899753257739527748658275851896566559794374985495227254466655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1263988446025877327235051000801573618268887683899160077364025070236924038280837593426891341757879057761308714169005435844045191608251146943136425160069873664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (69519364531423252997927805044086549004788822614453804255021378863030822105446067638479023796683348176871979279295298971422485538453813081872503383803843051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-51592908265529701372835193272404868091890220001497266238834368576123501288403706556779512475935825629274665486906520639635405791098136 : Int) * 1263988446025877327235051000801573618268887683899160077364025070236924038280837593426891341757879057761308714169005435844045191608251146943136425160069873664 + (1946105056082185313899816735207026642941412091443462488725459307804422616242812437892856700699555373481219469350131340521410895586894607 : Int) * 1085477265420952805904895409165857935610164332343532905453025996316518467103899753257739527748658275851896566559794374985495227254466655) * (69519364531423252997927805044086549004788822614453804255021378863030822105446067638479023796683348176871979279295298971422485538453813081872503383803843051520 : Int) = (-3304266529761633319297502353711422529997126464888705071796371617083511992213154112490695934800946785819926483122624793176924375804998544736755704906006788039 : Int) * 1085477265420952805904895409165857935610164332343532905453025996316518467103899753257739527748658275851896566559794374985495227254466655 * 1263988446025877327235051000801573618268887683899160077364025070236924038280837593426891341757879057761308714169005435844045191608251146943136425160069873664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082F01LogY) * q11EdgeS000G017082F01LogP6) / ((1 : Rat) - (q11EdgeS000G017082F01LogY ^ 2))))) = N3.frac (-3304266529761633319297502353711422529997126464888705071796371617083511992213154112490695934800946785819926483122624793176924375804998544736755704906006788039) (69519364531423252997927805044086549004788822614453804255021378863030822105446067638479023796683348176871979279295298971422485538453813081872503383803843051520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (69519364531423252997927805044086549004788822614453804255021378863030822105446067638479023796683348176871979279295298971422485538453813081872503383803843051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048474180962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (69519364531423252997927805044086549004788822614453804255021378863030822105446067638479023796683348176871979279295298971422485538453813081872503383803843051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3304266529761633319297502353711422529997126464888705071796371617083511992213154112490695934800946785819926483122624793176924375804998544736755704906006788039 : Int) * 1048474180962 + (1 : Int) * 69519364531423252997927805044086549004788822614453804255021378863030822105446067638479023796683348176871979279295298971422485538453813081872503383803843051520) * (69519364531423252997927805044086549004788822614453804255021378863030822105446067638479023796683348176871979279295298971422485538453813081872503383803843051520 : Int) = (-3304266529695328048463233852740457744664960797713910695083821944322330029995664145830552983344172233207418439706964102788316317934101300641864723172353243079 : Int) * 69519364531423252997927805044086549004788822614453804255021378863030822105446067638479023796683348176871979279295298971422485538453813081872503383803843051520 * 1048474180962 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082F01LogY) * q11EdgeS000G017082F01LogP6) / ((1 : Rat) - (q11EdgeS000G017082F01LogY ^ 2))))) + ((q11EdgeS000G017082F01LogUp - q11EdgeS000G017082F01LogDown) / q11EdgeS000G017082F01LogDown)) = N3.frac (-3304266529695328048463233852740457744664960797713910695083821944322330029995664145830552983344172233207418439706964102788316317934101300641864723172353243079) (69519364531423252997927805044086549004788822614453804255021378863030822105446067638479023796683348176871979279295298971422485538453813081872503383803843051520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G017082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (69519364531423252997927805044086549004788822614453804255021378863030822105446067638479023796683348176871979279295298971422485538453813081872503383803843051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6629883244650197315018444542320876026610262166448002267362726103118021212143522991035368327778181855857084205560235879080055765004521663844347322826752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3304266529695328048463233852740457744664960797713910695083821944322330029995664145830552983344172233207418439706964102788316317934101300641864723172353243079 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 69519364531423252997927805044086549004788822614453804255021378863030822105446067638479023796683348176871979279295298971422485538453813081872503383803843051520) * (6629883244650197315018444542320876026610262166448002267362726103118021212143522991035368327778181855857084205560235879080055765004521663844347322826752000000000000000000000 : Int) = (18066820101490501126447648403380597530621170999511223307978578664850612280135149808635051404849016809918038011780561245926059030011176138770568604531112002420130775795316969 : Int) * 69519364531423252997927805044086549004788822614453804255021378863030822105446067638479023796683348176871979279295298971422485538453813081872503383803843051520 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082F01LogY) * q11EdgeS000G017082F01LogP6) / ((1 : Rat) - (q11EdgeS000G017082F01LogY ^ 2))))) + ((q11EdgeS000G017082F01LogUp - q11EdgeS000G017082F01LogDown) / q11EdgeS000G017082F01LogDown)) + ((q11EdgeS000G017082F01LogK : Rat) * L2.hi)) = N3.frac (18066820101490501126447648403380597530621170999511223307978578664850612280135149808635051404849016809918038011780561245926059030011176138770568604531112002420130775795316969) (6629883244650197315018444542320876026610262166448002267362726103118021212143522991035368327778181855857084205560235879080055765004521663844347322826752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (736653693850021923890938282480097336290029129605333585262525122568669023571502554559485369753131317317453800617803986564450640556057962649371924758528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996233575387 : Int) * 736653693850021923890938282480097336290029129605333585262525122568669023571502554559485369753131317317453800617803986564450640556057962649371924758528000000000000000000000 ≤ (2007424455720464195890779243119202043542156148397773015874377364343708654716836849333681783583369343158208294833806278609197432389931121629470627342289032262584055477442079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266740490115211145572062917212850605833762621438284782206130970931145273124830660807028273501700224109004635101584787252938264002145833117810525755239098025829130047586304 rfl
  have hInt115 : (2007424455720464195890779243119202043542156148397773015874377364343708654716836849333681783583369343158208294833806278609197432389931121629470627342289032262584055477442079 : Int) * 1099511627776 < ((2996233575387 : Int)+1) * 736653693850021923890938282480097336290029129605333585262525122568669023571502554559485369753131317317453800617803986564450640556057962649371924758528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 469913203734810778318875365267246730456266508167048803056394151637523750446671893752457096251431093208449165516219199311512376553912129531561399003288901974170869952413695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082F01LogY) * q11EdgeS000G017082F01LogP6) / ((1 : Rat) - (q11EdgeS000G017082F01LogY ^ 2))))) + ((q11EdgeS000G017082F01LogK : Rat) * L2.lo))) = N3.frac (2996233575387) 1099511627776 := root129_rdn_cert (2996233575387 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6629883244650197315018444542320876026610262166448002267362726103118021212143522991035368327778181855857084205560235879080055765004521663844347322826752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996233575389 : Int)-1) * 6629883244650197315018444542320876026610262166448002267362726103118021212143522991035368327778181855857084205560235879080055765004521663844347322826752000000000000000000000 < (18066820101490501126447648403380597530621170999511223307978578664850612280135149808635051404849016809918038011780561245926059030011176138770568604531112002420130775795316969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2723392785023660243854595386048889091305434006406862500896392605239940529658754172661512033428097102758462046349095562332438964826921582598755161149064725502661583064530943 rfl
  have hInt119 : (18066820101490501126447648403380597530621170999511223307978578664850612280135149808635051404849016809918038011780561245926059030011176138770568604531112002420130775795316969 : Int) * 1099511627776 ≤ (2996233575389 : Int) * 6629883244650197315018444542320876026610262166448002267362726103118021212143522991035368327778181855857084205560235879080055765004521663844347322826752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3906490459626537071163849156271986935304828160041139766466333497878080682484768818373856294350084753098622159211140316747616800177600081245592161677687274497338416935469056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082F01LogY) * q11EdgeS000G017082F01LogP6) / ((1 : Rat) - (q11EdgeS000G017082F01LogY ^ 2))))) + ((q11EdgeS000G017082F01LogUp - q11EdgeS000G017082F01LogDown) / q11EdgeS000G017082F01LogDown)) + ((q11EdgeS000G017082F01LogK : Rat) * L2.hi))) = N3.frac (2996233575389) 1099511627776 := root129_rup_cert (2996233575389 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G017082F01LogPositive.lo = N3.frac (2996233575387) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G017082F01LogPositive.hi = N3.frac (2996233575389) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996233575387 : Int) * 1099511627776 = (2996233575387 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082F01LogY) * q11EdgeS000G017082F01LogP6) / ((1 : Rat) - (q11EdgeS000G017082F01LogY ^ 2))))) + ((q11EdgeS000G017082F01LogK : Rat) * L2.lo))) = q11EdgeS000G017082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996233575389 : Int) * 1099511627776 = (2996233575389 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G017082F01LogY * q11EdgeS000G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082F01LogY) * q11EdgeS000G017082F01LogP6) / ((1 : Rat) - (q11EdgeS000G017082F01LogY ^ 2))))) + ((q11EdgeS000G017082F01LogUp - q11EdgeS000G017082F01LogDown) / q11EdgeS000G017082F01LogDown)) + ((q11EdgeS000G017082F01LogK : Rat) * L2.hi))) = q11EdgeS000G017082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G017082F01LogValue : QI := ⟨((2996233575387 : Rat) / 1099511627776), ((2996233575389 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G017082F01LogValue_exact : logI q11EdgeS000G017082F01LogArgument = q11EdgeS000G017082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G017082F01LogArgument q11EdgeS000G017082F01LogK q11EdgeS000G017082F01LogPositive q11EdgeS000G017082F01LogValue q11EdgeS000G017082F01LogK_exact q11EdgeS000G017082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F01LogArgument = N3.frac (23848134435099138390830151119261632909210121) (1563063115207179488583807040719528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563063115207179488583807040719528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563063115207179488583807040719528024999999 rfl
  have hInt7 : (0 : Int) * 1563063115207179488583807040719528025000000 < (23848134435099138390830151119261632909210121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23848134435099138390830151119261632909210120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G017082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082F01LogPositive.lo = N3.frac (2996233575387) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G017082F01LogPositive.hi = N3.frac (2996233575389) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G017082F01LogValue.lo = N3.frac (2996233575387) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G017082F01LogValue.hi = N3.frac (2996233575389) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2996233575387 : Int) * 1099511627776 = (2996233575387 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G017082F01LogPositive.lo = q11EdgeS000G017082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2996233575389 : Int) * 1099511627776 = (2996233575389 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G017082F01LogPositive.hi = q11EdgeS000G017082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G017082F01AtanMagnitude : Rat := ((4883304009774323444989 : Rat) / 38423732525000000000)
def q11EdgeS000G017082F01AtanReduced : Rat := ((38423732525000000000 : Rat) / 4883304009774323444989)
def q11EdgeS000G017082F01AtanRatio : Rat := ((38423732525000000000 : Rat) / 4883304009774323444989)
def q11EdgeS000G017082F01AtanDown : Rat := ((8651384515 : Rat) / 1099511627776)
def q11EdgeS000G017082F01AtanUp : Rat := ((2162846129 : Rat) / 274877906944)
def q11EdgeS000G017082F01AtanIndex : Nat := 0
theorem q11EdgeS000G017082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G017082F01AtanArgument = q11EdgeS000G017082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G017082F01AtanArgument = N3.frac (4883304009774323444989) (38423732525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (0 : Int) * 38423732525000000000 ≤ (4883304009774323444989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4883304009774323444989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G017082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G017082F01AtanMagnitude = N3.frac (4883304009774323444989) (38423732525000000000) := rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4883304009774323444989 : Int) * 38423732525000000000 = (4883304009774323444989 : Int) * 38423732525000000000 := rfl
  have hBridge11 : q11EdgeS000G017082F01AtanArgument = q11EdgeS000G017082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G017082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G017082F01AtanMagnitude = q11EdgeS000G017082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G017082F01AtanMagnitude = N3.frac (4883304009774323444989) (38423732525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (1 : Int) * 38423732525000000000 < (4883304009774323444989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4844880277249323444988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G017082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4883304009774323444989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4883304009774323444989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 38423732525000000000 * (4883304009774323444989 : Int) = (38423732525000000000 : Int) * 1 * (4883304009774323444989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G017082F01AtanMagnitude) = N3.frac (38423732525000000000) (4883304009774323444989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G017082F01AtanReduced = N3.frac (38423732525000000000) (4883304009774323444989) := rfl
  have hInt14 : (4883304009774323444989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4883304009774323444989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (38423732525000000000 : Int) * 4883304009774323444989 = (38423732525000000000 : Int) * 4883304009774323444989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G017082F01AtanMagnitude) = q11EdgeS000G017082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G017082F01AtanIndex_exact : atIdx q11EdgeS000G017082F01AtanReduced = q11EdgeS000G017082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G017082F01AtanReduced = N3.frac (38423732525000000000) (4883304009774323444989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4883304009774323444989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4883304009774323444988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (38423732525000000000 : Int) * 8 < (1 : Int) * 4883304009774323444989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4575914149574323444988 rfl
  have hBridge13 : q11EdgeS000G017082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G017082F01AtanIndex]
theorem q11EdgeS000G017082F01AtanRatio_exact : (q11EdgeS000G017082F01AtanReduced - (q11EdgeS000G017082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G017082F01AtanReduced * ((q11EdgeS000G017082F01AtanIndex : Rat) / 4)) = q11EdgeS000G017082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G017082F01AtanReduced = N3.frac (38423732525000000000) (4883304009774323444989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G017082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G017082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G017082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G017082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4883304009774323444989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4883304009774323444989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((38423732525000000000 : Int) * 1 - (0 : Int) * 4883304009774323444989) * (4883304009774323444989 : Int) = (38423732525000000000 : Int) * 4883304009774323444989 * 1 := rfl
  have hBridge16 : (q11EdgeS000G017082F01AtanReduced - ((q11EdgeS000G017082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (38423732525000000000) (4883304009774323444989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4883304009774323444989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38423732525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4883304009774323444989 * 1 := rfl
  have hBridge22 : (q11EdgeS000G017082F01AtanReduced * ((q11EdgeS000G017082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G017082F01AtanReduced * ((q11EdgeS000G017082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4883304009774323444989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4883304009774323444989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (38423732525000000000 : Int) * 1 * (4883304009774323444989 : Int) = (38423732525000000000 : Int) * 4883304009774323444989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082F01AtanReduced - ((q11EdgeS000G017082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082F01AtanReduced * ((q11EdgeS000G017082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38423732525000000000) (4883304009774323444989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G017082F01AtanRatio = N3.frac (38423732525000000000) (4883304009774323444989) := rfl
  have hInt35 : (4883304009774323444989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4883304009774323444989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (38423732525000000000 : Int) * 4883304009774323444989 = (38423732525000000000 : Int) * 4883304009774323444989 := rfl
  have hBridge38 : ((q11EdgeS000G017082F01AtanReduced - ((q11EdgeS000G017082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082F01AtanReduced * ((q11EdgeS000G017082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G017082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G017082F01AtanDown_exact : rdn q11EdgeS000G017082F01AtanRatio = q11EdgeS000G017082F01AtanDown := by
  have hBridge1 : q11EdgeS000G017082F01AtanRatio = N3.frac (38423732525000000000) (4883304009774323444989) := rfl
  have hInt2 : 0 < (4883304009774323444989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8651384515 : Int) * 4883304009774323444989 ≤ (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1593394117820711054665 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 < ((8651384515 : Int)+1) * 4883304009774323444989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3289909891953612390323 rfl
  have hBridge5 : (rdn q11EdgeS000G017082F01AtanRatio) = N3.frac (8651384515) 1099511627776 := root129_rdn_cert (8651384515 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082F01AtanDown = N3.frac (8651384515) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8651384515 : Int) * 1099511627776 = (8651384515 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G017082F01AtanRatio) = q11EdgeS000G017082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G017082F01AtanUp_exact : rup q11EdgeS000G017082F01AtanRatio = q11EdgeS000G017082F01AtanUp := by
  have hBridge1 : q11EdgeS000G017082F01AtanRatio = N3.frac (38423732525000000000) (4883304009774323444989) := rfl
  have hInt2 : 0 < (4883304009774323444989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8651384516 : Int)-1) * 4883304009774323444989 < (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1593394117820711054664 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 ≤ (8651384516 : Int) * 4883304009774323444989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3289909891953612390324 rfl
  have hBridge5 : (rup q11EdgeS000G017082F01AtanRatio) = N3.frac (8651384516) 1099511627776 := root129_rup_cert (8651384516 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082F01AtanUp = N3.frac (2162846129) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8651384516 : Int) * 274877906944 = (2162846129 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G017082F01AtanRatio) = q11EdgeS000G017082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G017082F01AtanH0 : Rat := ((1789462236672193704160336271782332552092966828313214373569664378158120617188022735793437850371265314176258846221869453903593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G017082F01AtanH1 : Rat := ((493394677334103748016277632960993198188625129524808947894774127518008037042679865011315399297907871 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G017082F01AtanH2 : Rat := ((1224370871332180887269210042574831760225452770286662109581510209775245280893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G017082F01AtanH3 : Rat := ((144681695195254874658390088323787604477389199874799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G017082F01AtanH4 : Rat := ((13297510397674683485700911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G017082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082F01AtanP1 : Rat := ((74846454026381785225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G017082F01AtanP2 : Rat := ((5601991680323282149257682891658028300625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G017082F01AtanP3 : Rat := ((419289212757489783855961984925862182162306280524060483265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G017082F01AtanP4 : Rat := ((31382310786411270220972626818321898649629461196910979237412735458173425375390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G017082F01AtanP5 : Rat := ((2348854681516756344706900527905834475797197009608124520717344271170203277918880425149870469228515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G017082F01AtanP6 : Rat := ((175803443934795533715824016969193271727019863473454162130636557514925185305801161770127111529831081370600420664306640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G017082F01AtanH6_exact : hsum (-q11EdgeS000G017082F01AtanDown ^ 2) 6 0 = q11EdgeS000G017082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G017082F01AtanDown = N3.frac (8651384515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8651384515 : Int) * (8651384515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74846454026381785225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F01AtanDown ^ 2) = (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) := pow_two q11EdgeS000G017082F01AtanDown
  have hBridge8 : (q11EdgeS000G017082F01AtanDown ^ 2) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F01AtanDown ^ 2)) = N3.frac (-74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G017082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G017082F01AtanH5_exact : hsum (-q11EdgeS000G017082F01AtanDown ^ 2) 5 1 = q11EdgeS000G017082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G017082F01AtanDown = N3.frac (8651384515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8651384515 : Int) * (8651384515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74846454026381785225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F01AtanDown ^ 2) = (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) := pow_two q11EdgeS000G017082F01AtanDown
  have hBridge8 : (q11EdgeS000G017082F01AtanDown ^ 2) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F01AtanDown ^ 2)) = N3.frac (-74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-74846454026381785225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F01AtanDown ^ 2)) * q11EdgeS000G017082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082F01AtanDown ^ 2)) * q11EdgeS000G017082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082F01AtanDown ^ 2)) * q11EdgeS000G017082F01AtanH6)) = q11EdgeS000G017082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F01AtanDown ^ 2) 5 0 q11EdgeS000G017082F01AtanH6 q11EdgeS000G017082F01AtanH5 q11EdgeS000G017082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d00e20ed7e8a489f : q11EdgeS000G017082F01AtanH4 = N3.frac (13297510397674683485700911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F01AtanH4_exact : hsum (-q11EdgeS000G017082F01AtanDown ^ 2) 4 2 = q11EdgeS000G017082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G017082F01AtanDown = N3.frac (8651384515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8651384515 : Int) * (8651384515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74846454026381785225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F01AtanDown ^ 2) = (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) := pow_two q11EdgeS000G017082F01AtanDown
  have hBridge8 : (q11EdgeS000G017082F01AtanDown ^ 2) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F01AtanDown ^ 2)) = N3.frac (-74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F01AtanH4 = N3.frac (13297510397674683485700911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d00e20ed7e8a489f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-74846454026381785225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-74846454026381785225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F01AtanDown ^ 2)) * q11EdgeS000G017082F01AtanH5) = N3.frac (-74846454026381785225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-74846454026381785225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297510397674683485700911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082F01AtanDown ^ 2)) * q11EdgeS000G017082F01AtanH5)) = N3.frac (13297510397674683485700911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297510397674683485700911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297510397674683485700911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082F01AtanDown ^ 2)) * q11EdgeS000G017082F01AtanH5)) = q11EdgeS000G017082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F01AtanDown ^ 2) 4 1 q11EdgeS000G017082F01AtanH5 q11EdgeS000G017082F01AtanH4 q11EdgeS000G017082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0687961c1b19bcee : q11EdgeS000G017082F01AtanH3 = N3.frac (144681695195254874658390088323787604477389199874799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F01AtanH3_exact : hsum (-q11EdgeS000G017082F01AtanDown ^ 2) 3 3 = q11EdgeS000G017082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G017082F01AtanDown = N3.frac (8651384515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8651384515 : Int) * (8651384515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74846454026381785225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F01AtanDown ^ 2) = (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) := pow_two q11EdgeS000G017082F01AtanDown
  have hBridge8 : (q11EdgeS000G017082F01AtanDown ^ 2) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F01AtanDown ^ 2)) = N3.frac (-74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F01AtanH3 = N3.frac (144681695195254874658390088323787604477389199874799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0687961c1b19bcee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F01AtanH4 = N3.frac (13297510397674683485700911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d00e20ed7e8a489f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-74846454026381785225 : Int) * (13297510397674683485700911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-995271500644891967815730732059209792588839975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F01AtanDown ^ 2)) * q11EdgeS000G017082F01AtanH4) = N3.frac (-995271500644891967815730732059209792588839975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-995271500644891967815730732059209792588839975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144681695195254874658390088323787604477389199874799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082F01AtanDown ^ 2)) * q11EdgeS000G017082F01AtanH4)) = N3.frac (144681695195254874658390088323787604477389199874799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144681695195254874658390088323787604477389199874799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144681695195254874658390088323787604477389199874799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082F01AtanDown ^ 2)) * q11EdgeS000G017082F01AtanH4)) = q11EdgeS000G017082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F01AtanDown ^ 2) 3 2 q11EdgeS000G017082F01AtanH4 q11EdgeS000G017082F01AtanH3 q11EdgeS000G017082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a8aedef06e6a9389 : q11EdgeS000G017082F01AtanH2 = N3.frac (1224370871332180887269210042574831760225452770286662109581510209775245280893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F01AtanH2_exact : hsum (-q11EdgeS000G017082F01AtanDown ^ 2) 2 4 = q11EdgeS000G017082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G017082F01AtanDown = N3.frac (8651384515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8651384515 : Int) * (8651384515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74846454026381785225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F01AtanDown ^ 2) = (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) := pow_two q11EdgeS000G017082F01AtanDown
  have hBridge8 : (q11EdgeS000G017082F01AtanDown ^ 2) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F01AtanDown ^ 2)) = N3.frac (-74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F01AtanH2 = N3.frac (1224370871332180887269210042574831760225452770286662109581510209775245280893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a8aedef06e6a9389
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F01AtanH3 = N3.frac (144681695195254874658390088323787604477389199874799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0687961c1b19bcee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-74846454026381785225 : Int) * (144681695195254874658390088323787604477389199874799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-10828911847890626403025088002154248598714049628365679352577544108044775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F01AtanDown ^ 2)) * q11EdgeS000G017082F01AtanH3) = N3.frac (-10828911847890626403025088002154248598714049628365679352577544108044775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-10828911847890626403025088002154248598714049628365679352577544108044775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224370871332180887269210042574831760225452770286662109581510209775245280893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082F01AtanDown ^ 2)) * q11EdgeS000G017082F01AtanH3)) = N3.frac (1224370871332180887269210042574831760225452770286662109581510209775245280893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224370871332180887269210042574831760225452770286662109581510209775245280893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224370871332180887269210042574831760225452770286662109581510209775245280893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082F01AtanDown ^ 2)) * q11EdgeS000G017082F01AtanH3)) = q11EdgeS000G017082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F01AtanDown ^ 2) 2 3 q11EdgeS000G017082F01AtanH3 q11EdgeS000G017082F01AtanH2 q11EdgeS000G017082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cfcf92ae5fa4ad55 : q11EdgeS000G017082F01AtanH1 = N3.frac (493394677334103748016277632960993198188625129524808947894774127518008037042679865011315399297907871) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F01AtanH1_exact : hsum (-q11EdgeS000G017082F01AtanDown ^ 2) 1 5 = q11EdgeS000G017082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G017082F01AtanDown = N3.frac (8651384515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8651384515 : Int) * (8651384515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74846454026381785225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F01AtanDown ^ 2) = (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) := pow_two q11EdgeS000G017082F01AtanDown
  have hBridge8 : (q11EdgeS000G017082F01AtanDown ^ 2) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F01AtanDown ^ 2)) = N3.frac (-74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F01AtanH1 = N3.frac (493394677334103748016277632960993198188625129524808947894774127518008037042679865011315399297907871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cfcf92ae5fa4ad55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F01AtanH2 = N3.frac (1224370871332180887269210042574831760225452770286662109581510209775245280893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a8aedef06e6a9389
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-74846454026381785225 : Int) * (1224370871332180887269210042574831760225452770286662109581510209775245280893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-18327963626481016972381164173340284599615139577841962992483888924719612648102043988842784441185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F01AtanDown ^ 2)) * q11EdgeS000G017082F01AtanH2) = N3.frac (-18327963626481016972381164173340284599615139577841962992483888924719612648102043988842784441185) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-18327963626481016972381164173340284599615139577841962992483888924719612648102043988842784441185 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493394677334103748016277632960993198188625129524808947894774127518008037042679865011315399297907871 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082F01AtanDown ^ 2)) * q11EdgeS000G017082F01AtanH2)) = N3.frac (493394677334103748016277632960993198188625129524808947894774127518008037042679865011315399297907871) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493394677334103748016277632960993198188625129524808947894774127518008037042679865011315399297907871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493394677334103748016277632960993198188625129524808947894774127518008037042679865011315399297907871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082F01AtanDown ^ 2)) * q11EdgeS000G017082F01AtanH2)) = q11EdgeS000G017082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F01AtanDown ^ 2) 1 4 q11EdgeS000G017082F01AtanH2 q11EdgeS000G017082F01AtanH1 q11EdgeS000G017082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_56b0bba7fde69583 : q11EdgeS000G017082F01AtanH0 = N3.frac (1789462236672193704160336271782332552092966828313214373569664378158120617188022735793437850371265314176258846221869453903593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F01AtanH0_exact : hsum (-q11EdgeS000G017082F01AtanDown ^ 2) 0 6 = q11EdgeS000G017082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G017082F01AtanDown = N3.frac (8651384515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8651384515 : Int) * (8651384515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74846454026381785225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F01AtanDown ^ 2) = (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) := pow_two q11EdgeS000G017082F01AtanDown
  have hBridge8 : (q11EdgeS000G017082F01AtanDown ^ 2) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F01AtanDown ^ 2)) = N3.frac (-74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F01AtanH0 = N3.frac (1789462236672193704160336271782332552092966828313214373569664378158120617188022735793437850371265314176258846221869453903593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_56b0bba7fde69583
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F01AtanH1 = N3.frac (493394677334103748016277632960993198188625129524808947894774127518008037042679865011315399297907871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cfcf92ae5fa4ad55
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-74846454026381785225 : Int) * (493394677334103748016277632960993198188625129524808947894774127518008037042679865011315399297907871 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-36928842033948471215714415754676817519286117437520821982555924548184869648212084906379451870203008822051955244559005975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F01AtanDown ^ 2)) * q11EdgeS000G017082F01AtanH1) = N3.frac (-36928842033948471215714415754676817519286117437520821982555924548184869648212084906379451870203008822051955244559005975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-36928842033948471215714415754676817519286117437520821982555924548184869648212084906379451870203008822051955244559005975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789462236672193704160336271782332552092966828313214373569664378158120617188022735793437850371265314176258846221869453903593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082F01AtanDown ^ 2)) * q11EdgeS000G017082F01AtanH1)) = N3.frac (1789462236672193704160336271782332552092966828313214373569664378158120617188022735793437850371265314176258846221869453903593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789462236672193704160336271782332552092966828313214373569664378158120617188022735793437850371265314176258846221869453903593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789462236672193704160336271782332552092966828313214373569664378158120617188022735793437850371265314176258846221869453903593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082F01AtanDown ^ 2)) * q11EdgeS000G017082F01AtanH1)) = q11EdgeS000G017082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F01AtanDown ^ 2) 0 5 q11EdgeS000G017082F01AtanH1 q11EdgeS000G017082F01AtanH0 q11EdgeS000G017082F01AtanH1_exact hBridge33
theorem q11EdgeS000G017082F01AtanP0_exact : (q11EdgeS000G017082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G017082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G017082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fa9b3e76b7ca8038 : q11EdgeS000G017082F01AtanP1 = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F01AtanP1_exact : (q11EdgeS000G017082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G017082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G017082F01AtanP1 = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa9b3e76b7ca8038
  have hBridge2 : q11EdgeS000G017082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082F01AtanDown = N3.frac (8651384515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8651384515 : Int) * (8651384515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74846454026381785225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F01AtanDown ^ 2) = (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) := pow_two q11EdgeS000G017082F01AtanDown
  have hBridge10 : (q11EdgeS000G017082F01AtanDown ^ 2) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (74846454026381785225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74846454026381785225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F01AtanP0 * (q11EdgeS000G017082F01AtanDown ^ 2)) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74846454026381785225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (74846454026381785225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F01AtanP0 * (q11EdgeS000G017082F01AtanDown ^ 2)) = q11EdgeS000G017082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F01AtanDown ^ 2) 0 q11EdgeS000G017082F01AtanP0 q11EdgeS000G017082F01AtanP1 q11EdgeS000G017082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4237d68043447f57 : q11EdgeS000G017082F01AtanP2 = N3.frac (5601991680323282149257682891658028300625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F01AtanP2_exact : (q11EdgeS000G017082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G017082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G017082F01AtanP2 = N3.frac (5601991680323282149257682891658028300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4237d68043447f57
  have hBridge2 : q11EdgeS000G017082F01AtanP1 = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa9b3e76b7ca8038
  have hBridge3 : q11EdgeS000G017082F01AtanDown = N3.frac (8651384515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8651384515 : Int) * (8651384515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74846454026381785225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F01AtanDown ^ 2) = (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) := pow_two q11EdgeS000G017082F01AtanDown
  have hBridge10 : (q11EdgeS000G017082F01AtanDown ^ 2) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74846454026381785225 : Int) * (74846454026381785225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5601991680323282149257682891658028300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F01AtanP1 * (q11EdgeS000G017082F01AtanDown ^ 2)) = N3.frac (5601991680323282149257682891658028300625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5601991680323282149257682891658028300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5601991680323282149257682891658028300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F01AtanP1 * (q11EdgeS000G017082F01AtanDown ^ 2)) = q11EdgeS000G017082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F01AtanDown ^ 2) 1 q11EdgeS000G017082F01AtanP1 q11EdgeS000G017082F01AtanP2 q11EdgeS000G017082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2b4b67c9b3664178 : q11EdgeS000G017082F01AtanP3 = N3.frac (419289212757489783855961984925862182162306280524060483265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F01AtanP3_exact : (q11EdgeS000G017082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G017082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G017082F01AtanP3 = N3.frac (419289212757489783855961984925862182162306280524060483265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2b4b67c9b3664178
  have hBridge2 : q11EdgeS000G017082F01AtanP2 = N3.frac (5601991680323282149257682891658028300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4237d68043447f57
  have hBridge3 : q11EdgeS000G017082F01AtanDown = N3.frac (8651384515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8651384515 : Int) * (8651384515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74846454026381785225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F01AtanDown ^ 2) = (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) := pow_two q11EdgeS000G017082F01AtanDown
  have hBridge10 : (q11EdgeS000G017082F01AtanDown ^ 2) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5601991680323282149257682891658028300625 : Int) * (74846454026381785225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (419289212757489783855961984925862182162306280524060483265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F01AtanP2 * (q11EdgeS000G017082F01AtanDown ^ 2)) = N3.frac (419289212757489783855961984925862182162306280524060483265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (419289212757489783855961984925862182162306280524060483265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (419289212757489783855961984925862182162306280524060483265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F01AtanP2 * (q11EdgeS000G017082F01AtanDown ^ 2)) = q11EdgeS000G017082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F01AtanDown ^ 2) 2 q11EdgeS000G017082F01AtanP2 q11EdgeS000G017082F01AtanP3 q11EdgeS000G017082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_264c40dd682f4bd4 : q11EdgeS000G017082F01AtanP4 = N3.frac (31382310786411270220972626818321898649629461196910979237412735458173425375390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F01AtanP4_exact : (q11EdgeS000G017082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G017082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G017082F01AtanP4 = N3.frac (31382310786411270220972626818321898649629461196910979237412735458173425375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_264c40dd682f4bd4
  have hBridge2 : q11EdgeS000G017082F01AtanP3 = N3.frac (419289212757489783855961984925862182162306280524060483265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2b4b67c9b3664178
  have hBridge3 : q11EdgeS000G017082F01AtanDown = N3.frac (8651384515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8651384515 : Int) * (8651384515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74846454026381785225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F01AtanDown ^ 2) = (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) := pow_two q11EdgeS000G017082F01AtanDown
  have hBridge10 : (q11EdgeS000G017082F01AtanDown ^ 2) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (419289212757489783855961984925862182162306280524060483265625 : Int) * (74846454026381785225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (31382310786411270220972626818321898649629461196910979237412735458173425375390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F01AtanP3 * (q11EdgeS000G017082F01AtanDown ^ 2)) = N3.frac (31382310786411270220972626818321898649629461196910979237412735458173425375390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31382310786411270220972626818321898649629461196910979237412735458173425375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (31382310786411270220972626818321898649629461196910979237412735458173425375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F01AtanP3 * (q11EdgeS000G017082F01AtanDown ^ 2)) = q11EdgeS000G017082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F01AtanDown ^ 2) 3 q11EdgeS000G017082F01AtanP3 q11EdgeS000G017082F01AtanP4 q11EdgeS000G017082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_36d87f72a93cbd8d : q11EdgeS000G017082F01AtanP5 = N3.frac (2348854681516756344706900527905834475797197009608124520717344271170203277918880425149870469228515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F01AtanP5_exact : (q11EdgeS000G017082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G017082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G017082F01AtanP5 = N3.frac (2348854681516756344706900527905834475797197009608124520717344271170203277918880425149870469228515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_36d87f72a93cbd8d
  have hBridge2 : q11EdgeS000G017082F01AtanP4 = N3.frac (31382310786411270220972626818321898649629461196910979237412735458173425375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_264c40dd682f4bd4
  have hBridge3 : q11EdgeS000G017082F01AtanDown = N3.frac (8651384515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8651384515 : Int) * (8651384515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74846454026381785225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F01AtanDown ^ 2) = (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) := pow_two q11EdgeS000G017082F01AtanDown
  have hBridge10 : (q11EdgeS000G017082F01AtanDown ^ 2) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31382310786411270220972626818321898649629461196910979237412735458173425375390625 : Int) * (74846454026381785225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2348854681516756344706900527905834475797197009608124520717344271170203277918880425149870469228515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F01AtanP4 * (q11EdgeS000G017082F01AtanDown ^ 2)) = N3.frac (2348854681516756344706900527905834475797197009608124520717344271170203277918880425149870469228515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2348854681516756344706900527905834475797197009608124520717344271170203277918880425149870469228515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2348854681516756344706900527905834475797197009608124520717344271170203277918880425149870469228515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F01AtanP4 * (q11EdgeS000G017082F01AtanDown ^ 2)) = q11EdgeS000G017082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F01AtanDown ^ 2) 4 q11EdgeS000G017082F01AtanP4 q11EdgeS000G017082F01AtanP5 q11EdgeS000G017082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_265586130b084fea : q11EdgeS000G017082F01AtanP6 = N3.frac (175803443934795533715824016969193271727019863473454162130636557514925185305801161770127111529831081370600420664306640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G017082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F01AtanP6_exact : (q11EdgeS000G017082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G017082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G017082F01AtanP6 = N3.frac (175803443934795533715824016969193271727019863473454162130636557514925185305801161770127111529831081370600420664306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_265586130b084fea
  have hBridge2 : q11EdgeS000G017082F01AtanP5 = N3.frac (2348854681516756344706900527905834475797197009608124520717344271170203277918880425149870469228515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_36d87f72a93cbd8d
  have hBridge3 : q11EdgeS000G017082F01AtanDown = N3.frac (8651384515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8651384515 : Int) * (8651384515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74846454026381785225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F01AtanDown ^ 2) = (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanDown) := pow_two q11EdgeS000G017082F01AtanDown
  have hBridge10 : (q11EdgeS000G017082F01AtanDown ^ 2) = N3.frac (74846454026381785225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2348854681516756344706900527905834475797197009608124520717344271170203277918880425149870469228515625 : Int) * (74846454026381785225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (175803443934795533715824016969193271727019863473454162130636557514925185305801161770127111529831081370600420664306640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F01AtanP5 * (q11EdgeS000G017082F01AtanDown ^ 2)) = N3.frac (175803443934795533715824016969193271727019863473454162130636557514925185305801161770127111529831081370600420664306640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (175803443934795533715824016969193271727019863473454162130636557514925185305801161770127111529831081370600420664306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (175803443934795533715824016969193271727019863473454162130636557514925185305801161770127111529831081370600420664306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F01AtanP5 * (q11EdgeS000G017082F01AtanDown ^ 2)) = q11EdgeS000G017082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F01AtanDown ^ 2) 5 q11EdgeS000G017082F01AtanP5 q11EdgeS000G017082F01AtanP6 q11EdgeS000G017082F01AtanP5_exact hBridge19
def q11EdgeS000G017082F01AtanSeries : QI := ⟨((243305069587687127444165738522085454110243734587130658530496428932796408324811537247146096912853265891483434794351513455705501943760334187011902895237917210385 : Rat) / (9009 * 2 ^ 520)), ((243305069615810960133962514642629528415499169446832850066878155673885711551070967463707255182174556113808036863953921905588243227775418444415129763468047124719 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G017082F01AtanShifted : QI := ⟨((243305069587687127444165738522085454110243734587130658530496428932796408324811537247146096912853265891483434794351513455705501943760334187011902895237917210385 : Rat) / (9009 * 2 ^ 520)), ((243305069615810960133962514642629528415499169446832850066878155673885711551070967463707255182174556113808036863953921905588243227775418444415129763468047124719 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G017082F01AtanPositive : QI := ⟨((4609071216097696027522345408365492494233224364772428016153392822863793058260124633093618004345754585536115574086293763231564786570742861261633239731695961019103878630267093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4609071216100378125228606965126360159677687645984949842923444071727830276288130827539806697832673511646979731913327761593568007840095746687443510693739126991298807615117655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G017082F01AtanValue : QI := ⟨((429614405049 : Rat) / 274877906944), ((859228810099 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e1ef940e75d3d217 : q11EdgeS000G017082F01AtanSeries.lo = N3.frac (243305069587687127444165738522085454110243734587130658530496428932796408324811537247146096912853265891483434794351513455705501943760334187011902895237917210385) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c533b39b5a2c05c4 : q11EdgeS000G017082F01AtanSeries.hi = N3.frac (243305069615810960133962514642629528415499169446832850066878155673885711551070967463707255182174556113808036863953921905588243227775418444415129763468047124719) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F01AtanSeries_exact : atser q11EdgeS000G017082F01AtanRatio = q11EdgeS000G017082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G017082F01AtanRatio q11EdgeS000G017082F01AtanDown q11EdgeS000G017082F01AtanUp q11EdgeS000G017082F01AtanH0 q11EdgeS000G017082F01AtanP6 q11EdgeS000G017082F01AtanSeries
    q11EdgeS000G017082F01AtanDown_exact q11EdgeS000G017082F01AtanUp_exact q11EdgeS000G017082F01AtanH0_exact q11EdgeS000G017082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F01AtanDown = N3.frac (8651384515) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082F01AtanUp = N3.frac (2162846129) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G017082F01AtanH0 = N3.frac (1789462236672193704160336271782332552092966828313214373569664378158120617188022735793437850371265314176258846221869453903593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_56b0bba7fde69583
  have hBridge7 : q11EdgeS000G017082F01AtanP6 = N3.frac (175803443934795533715824016969193271727019863473454162130636557514925185305801161770127111529831081370600420664306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_265586130b084fea
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (8651384515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8651384515 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G017082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (8651384515 : Int) * (1789462236672193704160336271782332552092966828313214373569664378158120617188022735793437850371265314176258846221869453903593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (15481325884523081743253224298890503291757524058877606401376019674944268929042702739911284457316851740021095762835647647853050783062395 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanH0) = N3.frac (15481325884523081743253224298890503291757524058877606401376019674944268929042702739911284457316851740021095762835647647853050783062395) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8651384515 : Int) * (175803443934795533715824016969193271727019863473454162130636557514925185305801161770127111529831081370600420664306640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1520943192541160750080240310872375903061326953951655451819288520777530629538113710607087682270858577935317455587668483914794921875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanP6) = N3.frac (1520943192541160750080240310872375903061326953951655451819288520777530629538113710607087682270858577935317455587668483914794921875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1520943192541160750080240310872375903061326953951655451819288520777530629538113710607087682270858577935317455587668483914794921875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1520943192541160750080240310872375903061326953951655451819288520777530629538113710607087682270858577935317455587668483914794921875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanP6) / (13 : Rat)) = N3.frac (1520943192541160750080240310872375903061326953951655451819288520777530629538113710607087682270858577935317455587668483914794921875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((15481325884523081743253224298890503291757524058877606401376019674944268929042702739911284457316851740021095762835647647853050783062395 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1520943192541160750080240310872375903061326953951655451819288520777530629538113710607087682270858577935317455587668483914794921875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (243305069587687127444165738522085454110243734587130658530496428932796408324811537247146096912853265891483434794351513455705501943760334187011902895237917210385 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanH0) - ((q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanP6) / (13 : Rat))) = N3.frac (243305069587687127444165738522085454110243734587130658530496428932796408324811537247146096912853265891483434794351513455705501943760334187011902895237917210385) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((15481325884523081743253224298890503291757524058877606401376019674944268929042702739911284457316851740021095762835647647853050783062395 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1520943192541160750080240310872375903061326953951655451819288520777530629538113710607087682270858577935317455587668483914794921875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (243305069587687127444165740630112718972292534198343729399609430575795566501805993468679986710510718431309037695775041083115490962110327631520421601143678929135 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanH0) + ((q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanP6) / (13 : Rat))) = N3.frac (243305069587687127444165740630112718972292534198343729399609430575795566501805993468679986710510718431309037695775041083115490962110327631520421601143678929135) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2162846129 : Int) * 1099511627776 - (8651384515 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G017082F01AtanUp - q11EdgeS000G017082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((243305069587687127444165740630112718972292534198343729399609430575795566501805993468679986710510718431309037695775041083115490962110327631520421601143678929135 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (243305069615810960133962514642629528415499169446832850066878155673885711551070967463707255182174556113808036863953921905588243227775418444415129763468047124719 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanH0) + ((q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G017082F01AtanUp - q11EdgeS000G017082F01AtanDown)) = N3.frac (243305069615810960133962514642629528415499169446832850066878155673885711551070967463707255182174556113808036863953921905588243227775418444415129763468047124719) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G017082F01AtanSeries.lo = N3.frac (243305069587687127444165738522085454110243734587130658530496428932796408324811537247146096912853265891483434794351513455705501943760334187011902895237917210385) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1ef940e75d3d217
  have hBridge52 : q11EdgeS000G017082F01AtanSeries.hi = N3.frac (243305069615810960133962514642629528415499169446832850066878155673885711551070967463707255182174556113808036863953921905588243227775418444415129763468047124719) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c533b39b5a2c05c4
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (243305069587687127444165738522085454110243734587130658530496428932796408324811537247146096912853265891483434794351513455705501943760334187011902895237917210385 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (243305069587687127444165738522085454110243734587130658530496428932796408324811537247146096912853265891483434794351513455705501943760334187011902895237917210385 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanH0) - ((q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanP6) / (13 : Rat))) = q11EdgeS000G017082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (243305069615810960133962514642629528415499169446832850066878155673885711551070967463707255182174556113808036863953921905588243227775418444415129763468047124719 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (243305069615810960133962514642629528415499169446832850066878155673885711551070967463707255182174556113808036863953921905588243227775418444415129763468047124719 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanH0) + ((q11EdgeS000G017082F01AtanDown * q11EdgeS000G017082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G017082F01AtanUp - q11EdgeS000G017082F01AtanDown)) = q11EdgeS000G017082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3b1e9fc5d4885d72 : q11EdgeS000G017082F01AtanShifted.lo = N3.frac (243305069587687127444165738522085454110243734587130658530496428932796408324811537247146096912853265891483434794351513455705501943760334187011902895237917210385) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b04fb5cd7f6ede3c : q11EdgeS000G017082F01AtanShifted.hi = N3.frac (243305069615810960133962514642629528415499169446832850066878155673885711551070967463707255182174556113808036863953921905588243227775418444415129763468047124719) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F01AtanShifted_exact : atanS q11EdgeS000G017082F01AtanReduced = q11EdgeS000G017082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G017082F01AtanReduced q11EdgeS000G017082F01AtanRatio q11EdgeS000G017082F01AtanIndex q11EdgeS000G017082F01AtanSeries q11EdgeS000G017082F01AtanShifted
    q11EdgeS000G017082F01AtanIndex_exact q11EdgeS000G017082F01AtanRatio_exact q11EdgeS000G017082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F01AtanSeries.lo = N3.frac (243305069587687127444165738522085454110243734587130658530496428932796408324811537247146096912853265891483434794351513455705501943760334187011902895237917210385) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1ef940e75d3d217
  have hBridge5 : q11EdgeS000G017082F01AtanSeries.hi = N3.frac (243305069615810960133962514642629528415499169446832850066878155673885711551070967463707255182174556113808036863953921905588243227775418444415129763468047124719) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c533b39b5a2c05c4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (243305069587687127444165738522085454110243734587130658530496428932796408324811537247146096912853265891483434794351513455705501943760334187011902895237917210385 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (243305069587687127444165738522085454110243734587130658530496428932796408324811537247146096912853265891483434794351513455705501943760334187011902895237917210385 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G017082F01AtanSeries.lo) = N3.frac (243305069587687127444165738522085454110243734587130658530496428932796408324811537247146096912853265891483434794351513455705501943760334187011902895237917210385) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (243305069615810960133962514642629528415499169446832850066878155673885711551070967463707255182174556113808036863953921905588243227775418444415129763468047124719 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (243305069615810960133962514642629528415499169446832850066878155673885711551070967463707255182174556113808036863953921905588243227775418444415129763468047124719 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G017082F01AtanSeries.hi) = N3.frac (243305069615810960133962514642629528415499169446832850066878155673885711551070967463707255182174556113808036863953921905588243227775418444415129763468047124719) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G017082F01AtanShifted.lo = N3.frac (243305069587687127444165738522085454110243734587130658530496428932796408324811537247146096912853265891483434794351513455705501943760334187011902895237917210385) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b1e9fc5d4885d72
  have hBridge17 : q11EdgeS000G017082F01AtanShifted.hi = N3.frac (243305069615810960133962514642629528415499169446832850066878155673885711551070967463707255182174556113808036863953921905588243227775418444415129763468047124719) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b04fb5cd7f6ede3c
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (243305069587687127444165738522085454110243734587130658530496428932796408324811537247146096912853265891483434794351513455705501943760334187011902895237917210385 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (243305069587687127444165738522085454110243734587130658530496428932796408324811537247146096912853265891483434794351513455705501943760334187011902895237917210385 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G017082F01AtanSeries.lo) = q11EdgeS000G017082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (243305069615810960133962514642629528415499169446832850066878155673885711551070967463707255182174556113808036863953921905588243227775418444415129763468047124719 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (243305069615810960133962514642629528415499169446832850066878155673885711551070967463707255182174556113808036863953921905588243227775418444415129763468047124719 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G017082F01AtanSeries.hi) = q11EdgeS000G017082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G017082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9cd945341098014d : q11EdgeS000G017082F01AtanPositive.lo = N3.frac (4609071216097696027522345408365492494233224364772428016153392822863793058260124633093618004345754585536115574086293763231564786570742861261633239731695961019103878630267093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e46194e089527c84 : q11EdgeS000G017082F01AtanPositive.hi = N3.frac (4609071216100378125228606965126360159677687645984949842923444071727830276288130827539806697832673511646979731913327761593568007840095746687443510693739126991298807615117655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F01AtanPositive_exact : atanP q11EdgeS000G017082F01AtanMagnitude = q11EdgeS000G017082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G017082F01AtanMagnitude q11EdgeS000G017082F01AtanReduced q11EdgeS000G017082F01AtanShifted q11EdgeS000G017082F01AtanPositive
    q11EdgeS000G017082F01AtanReduced_exact q11EdgeS000G017082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F01AtanMagnitude = N3.frac (4883304009774323444989) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (1 : Int) * 38423732525000000000 < (4883304009774323444989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4844880277249323444988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G017082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G017082F01AtanShifted.lo = N3.frac (243305069587687127444165738522085454110243734587130658530496428932796408324811537247146096912853265891483434794351513455705501943760334187011902895237917210385) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b1e9fc5d4885d72
  have hBridge24 : q11EdgeS000G017082F01AtanShifted.hi = N3.frac (243305069615810960133962514642629528415499169446832850066878155673885711551070967463707255182174556113808036863953921905588243227775418444415129763468047124719) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b04fb5cd7f6ede3c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (243305069615810960133962514642629528415499169446832850066878155673885711551070967463707255182174556113808036863953921905588243227775418444415129763468047124719 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4609071216097696027522345408365492494233224364772428016153392822863793058260124633093618004345754585536115574086293763231564786570742861261633239731695961019103878630267093057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082F01AtanShifted.hi) = N3.frac (4609071216097696027522345408365492494233224364772428016153392822863793058260124633093618004345754585536115574086293763231564786570742861261633239731695961019103878630267093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (243305069587687127444165738522085454110243734587130658530496428932796408324811537247146096912853265891483434794351513455705501943760334187011902895237917210385 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4609071216100378125228606965126360159677687645984949842923444071727830276288130827539806697832673511646979731913327761593568007840095746687443510693739126991298807615117655999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082F01AtanShifted.lo) = N3.frac (4609071216100378125228606965126360159677687645984949842923444071727830276288130827539806697832673511646979731913327761593568007840095746687443510693739126991298807615117655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G017082F01AtanPositive.lo = N3.frac (4609071216097696027522345408365492494233224364772428016153392822863793058260124633093618004345754585536115574086293763231564786570742861261633239731695961019103878630267093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cd945341098014d
  have hBridge46 : q11EdgeS000G017082F01AtanPositive.hi = N3.frac (4609071216100378125228606965126360159677687645984949842923444071727830276288130827539806697832673511646979731913327761593568007840095746687443510693739126991298807615117655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e46194e089527c84
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4609071216097696027522345408365492494233224364772428016153392822863793058260124633093618004345754585536115574086293763231564786570742861261633239731695961019103878630267093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4609071216097696027522345408365492494233224364772428016153392822863793058260124633093618004345754585536115574086293763231564786570742861261633239731695961019103878630267093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082F01AtanShifted.hi) = q11EdgeS000G017082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4609071216100378125228606965126360159677687645984949842923444071727830276288130827539806697832673511646979731913327761593568007840095746687443510693739126991298807615117655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4609071216100378125228606965126360159677687645984949842923444071727830276288130827539806697832673511646979731913327761593568007840095746687443510693739126991298807615117655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082F01AtanShifted.lo) = q11EdgeS000G017082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G017082F01AtanValue_exact : atanI q11EdgeS000G017082F01AtanArgument = q11EdgeS000G017082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G017082F01AtanArgument q11EdgeS000G017082F01AtanMagnitude q11EdgeS000G017082F01AtanPositive q11EdgeS000G017082F01AtanValue
    q11EdgeS000G017082F01AtanMagnitude_exact q11EdgeS000G017082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F01AtanArgument = N3.frac (4883304009774323444989) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (0 : Int) * 38423732525000000000 ≤ (4883304009774323444989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4883304009774323444989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G017082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082F01AtanPositive.lo = N3.frac (4609071216097696027522345408365492494233224364772428016153392822863793058260124633093618004345754585536115574086293763231564786570742861261633239731695961019103878630267093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cd945341098014d
  have hBridge10 : q11EdgeS000G017082F01AtanPositive.hi = N3.frac (4609071216100378125228606965126360159677687645984949842923444071727830276288130827539806697832673511646979731913327761593568007840095746687443510693739126991298807615117655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e46194e089527c84
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1718457620196 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4609071216097696027522345408365492494233224364772428016153392822863793058260124633093618004345754585536115574086293763231564786570742861261633239731695961019103878630267093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1042634466924095550558290379879356425551679206475484389117348604207217431377646543844844936176979958076976789865224675080993909287223049215218685178249099200112748749737951232 rfl
  have hInt13 : (4609071216097696027522345408365492494233224364772428016153392822863793058260124633093618004345754585536115574086293763231564786570742861261633239731695961019103878630267093057 : Int) * 1099511627776 < ((1718457620196 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1906363131729538660136592217992627650680293612804712679728148589310589505803324762649493089999427097100257023865294192891209917134965101386524985327019739199887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G017082F01AtanPositive.lo) = N3.frac (1718457620196) 1099511627776 := root129_rdn_cert (1718457620196 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1718457620198 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4609071216100378125228606965126360159677687645984949842923444071727830276288130827539806697832673511646979731913327761593568007840095746687443510693739126991298807615117655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1042634483136381521616832592974181201961619133063428405711083911709114105536776452399464721098692113317265573234585333130486079560112807829181943537560184505878453218101428223 rfl
  have hInt17 : (4609071216100378125228606965126360159677687645984949842923444071727830276288130827539806697832673511646979731913327761593568007840095746687443510693739126991298807615117655999 : Int) * 1099511627776 ≤ (1718457620198 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1906363115517252689078050004897802874270353686216768663134413281808692831644194854094873305077714941859968240495933534841717746862075342772561726967708653894121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G017082F01AtanPositive.hi) = N3.frac (1718457620198) 1099511627776 := root129_rup_cert (1718457620198 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G017082F01AtanValue.lo = N3.frac (429614405049) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G017082F01AtanValue.hi = N3.frac (859228810099) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718457620196 : Int) * 274877906944 = (429614405049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G017082F01AtanPositive.lo) = q11EdgeS000G017082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718457620198 : Int) * 549755813888 = (859228810099 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G017082F01AtanPositive.hi) = q11EdgeS000G017082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G017082F01 : EV := ⟨⟨((1609741741069 : Rat) / 1099511627776), ((804870870537 : Rat) / 549755813888)⟩, ⟨((2996233575387 : Rat) / 2199023255552), ((2996233575389 : Rat) / 2199023255552)⟩, ⟨((429614405049 : Rat) / 274877906944), ((859228810099 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G017082F01AtU_exact : edge q11EdgeS000G017082F01U q11EdgeS000G017082Y = q11EdgeS000G017082F01 := by
  refine q11Edge082_exact q11EdgeS000G017082F01U q11EdgeS000G017082Y q11EdgeS000G017082F01LogArgument q11EdgeS000G017082F01AtanArgument q11EdgeS000G017082F01LogValue q11EdgeS000G017082F01AtanValue q11EdgeS000G017082F01
    q11EdgeS000G017082F01LogArgument_exact q11EdgeS000G017082F01AtanArgument_exact q11EdgeS000G017082F01LogValue_exact q11EdgeS000G017082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F01U = N3.frac (4883304009774323444989) (1250225225792208805000) := rfl
  have hBridge5 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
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
  have hInt17 : 0 < (1250225225792208805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250225225792208804999 rfl
  have hInt18 : (0 : Int) * 1250225225792208805000 ≤ (4883304009774323444989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4883304009774323444989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G017082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250045045158441761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250045045158441760 rfl
  have hInt22 : (0 : Int) * 250045045158441761 ≤ (7684746505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7684746505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G017082F01LogValue.lo = N3.frac (2996233575387) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G017082F01LogValue.hi = N3.frac (2996233575389) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2996233575387 : Int) * (2199023255552 : Int) = (2996233575387 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F01LogValue.lo) = N3.frac (2996233575387) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2996233575389 : Int) * (2199023255552 : Int) = (2996233575389 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F01LogValue.hi) = N3.frac (2996233575389) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G017082F01AtanValue.lo = N3.frac (429614405049) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G017082F01AtanValue.hi = N3.frac (859228810099) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2996233575387 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797210319835 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F01LogValue.lo) - (1 : Rat)) = N3.frac (797210319835) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (549854869238963456929611907072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4883304009774323444989 : Int) * (797210319835 : Int) * (549854869238963456929611907072000 : Int) = (778604070296745271950083943611363 : Int) * 1250225225792208805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F01LogValue.lo) - (1 : Rat))) = N3.frac (778604070296745271950083943611363) (549854869238963456929611907072000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073935291482350501815648256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7684746505000000 : Int) * (429614405049 : Int) * (1073935291482350501815648256 : Int) = (51585590589030579746015625 : Int) * 250045045158441761 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G017082Y * q11EdgeS000G017082F01AtanValue.lo) = N3.frac (51585590589030579746015625) (1073935291482350501815648256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (549854869238963456929611907072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073935291482350501815648256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (549854869238963456929611907072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((778604070296745271950083943611363 : Int) * 1073935291482350501815648256 + (51585590589030579746015625 : Int) * 549854869238963456929611907072000) * (549854869238963456929611907072000 : Int) = (805015892678328928780043943611363 : Int) * 549854869238963456929611907072000 * 1073935291482350501815648256 := rfl
  have hBridge57 : ((q11EdgeS000G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F01AtanValue.lo)) = N3.frac (805015892678328928780043943611363) (549854869238963456929611907072000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2996233575389 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797210319837 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F01LogValue.hi) - (1 : Rat)) = N3.frac (797210319837) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4883304009774323444989 : Int) * (797210319837 : Int) * (2749274346194817284648059535360000 : Int) = (3893020351493492967769968364946793 : Int) * 1250225225792208805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F01LogValue.hi) - (1 : Rat))) = N3.frac (3893020351493492967769968364946793) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147870582964701003631296512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7684746505000000 : Int) * (859228810099 : Int) * (2147870582964701003631296512 : Int) = (103171181178181233656171875 : Int) * 250045045158441761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G017082Y * q11EdgeS000G017082F01AtanValue.hi) = N3.frac (103171181178181233656171875) (2147870582964701003631296512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147870582964701003631296512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3893020351493492967769968364946793 : Int) * 2147870582964701003631296512 + (103171181178181233656171875 : Int) * 2749274346194817284648059535360000) * (2749274346194817284648059535360000 : Int) = (4025079463401564946849868364946793 : Int) * 2749274346194817284648059535360000 * 2147870582964701003631296512 := rfl
  have hBridge77 : ((q11EdgeS000G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F01AtanValue.hi)) = N3.frac (4025079463401564946849868364946793) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (549854869238963456929611907072000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1609741741069 : Int) * 549854869238963456929611907072000 ≤ (805015892678328928780043943611363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302794671756026032385374120050688 rfl
  have hInt80 : (805015892678328928780043943611363 : Int) * 1099511627776 < ((1609741741069 : Int)+1) * 549854869238963456929611907072000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247060197482937424544237787021311 rfl
  have hBridge81 : (rdn ((q11EdgeS000G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F01AtanValue.lo))) = N3.frac (1609741741069) 1099511627776 := root129_rdn_cert (1609741741069 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749274346194817284648059535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1609741741074 : Int)-1) * 2749274346194817284648059535360000 < (4025079463401564946849868364946793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1424364418200098932610183219642367 rfl
  have hInt84 : (4025079463401564946849868364946793 : Int) * 1099511627776 ≤ (1609741741074 : Int) * 2749274346194817284648059535360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1324909927994718352037876315717632 rfl
  have hBridge85 : (rup ((q11EdgeS000G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F01AtanValue.hi))) = N3.frac (1609741741074) 1099511627776 := root129_rup_cert (1609741741074 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G017082F01.g.lo = N3.frac (1609741741069) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1609741741069 : Int) * 1099511627776 = (1609741741069 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F01AtanValue.lo))) = q11EdgeS000G017082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G017082F01.g.hi = N3.frac (804870870537) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1609741741074 : Int) * 549755813888 = (804870870537 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F01AtanValue.hi))) = q11EdgeS000G017082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G017082F01.l.lo = N3.frac (2996233575387) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2996233575387 : Int) * 2199023255552 = (2996233575387 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F01LogValue.lo) = q11EdgeS000G017082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G017082F01.l.hi = N3.frac (2996233575389) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2996233575389 : Int) * 2199023255552 = (2996233575389 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F01LogValue.hi) = q11EdgeS000G017082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G017082F01.a.lo = N3.frac (429614405049) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (429614405049 : Int) * 274877906944 = (429614405049 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G017082F01AtanValue.lo = q11EdgeS000G017082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G017082F01.a.hi = N3.frac (859228810099) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (859228810099 : Int) * 549755813888 = (859228810099 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G017082F01AtanValue.hi = q11EdgeS000G017082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G017082F01_exact : edge (q11EdgeS000G017082X + frequencyEdge 1) q11EdgeS000G017082Y = q11EdgeS000G017082F01 := by
  rw [q11EdgeS000G017082F01U_exact]
  exact q11EdgeS000G017082F01AtU_exact

end Li2Lean.P0.Q11Data
end
