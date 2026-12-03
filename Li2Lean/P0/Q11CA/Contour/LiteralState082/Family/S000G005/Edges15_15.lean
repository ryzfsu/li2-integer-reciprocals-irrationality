/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G005.Coordinates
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
def q11EdgeS000G005082E2U : Rat := ((31747010633044297769 : Rat) / 78126390273907405000)
def q11EdgeS000G005082E2LogArgument : Rat := ((1008442272837582591714986817846338377361 : Rat) / 6103732857230893568861166513834025000000)
def q11EdgeS000G005082E2AtanArgument : Rat := ((31747010633044297769 : Rat) / 754711006250000000)
theorem q11EdgeS000G005082E2U_exact : q11EdgeS000G005082X - 2 = q11EdgeS000G005082E2U := by
  have hBridge1 : q11EdgeS000G005082X = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187999791180859107769 : Int) * 1 - (2 : Int) * 78126390273907405000) * (78126390273907405000 : Int) = (31747010633044297769 : Int) * 78126390273907405000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G005082X - (2 : Rat)) = N3.frac (31747010633044297769) (78126390273907405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G005082E2U = N3.frac (31747010633044297769) (78126390273907405000) := rfl
  have hInt9 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31747010633044297769 : Int) * 78126390273907405000 = (31747010633044297769 : Int) * 78126390273907405000 := rfl
  have hBridge12 : (q11EdgeS000G005082X - (2 : Rat)) = q11EdgeS000G005082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G005082E2LogArgument_exact : q11EdgeS000G005082E2U ^ 2 + q11EdgeS000G005082Y ^ 2 = q11EdgeS000G005082E2LogArgument := by
  have hBridge1 : q11EdgeS000G005082E2U = N3.frac (31747010633044297769) (78126390273907405000) := rfl
  have hInt2 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31747010633044297769 : Int) * (31747010633044297769 : Int) * (6103732857230893568861166513834025000000 : Int) = (1007872684134627704175924317846338377361 : Int) * 78126390273907405000 * 78126390273907405000 := rfl
  have hBridge6 : (q11EdgeS000G005082E2U * q11EdgeS000G005082E2U) = N3.frac (1007872684134627704175924317846338377361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E2U ^ 2) = (q11EdgeS000G005082E2U * q11EdgeS000G005082E2U) := pow_two q11EdgeS000G005082E2U
  have hBridge8 : (q11EdgeS000G005082E2U ^ 2) = N3.frac (1007872684134627704175924317846338377361) (6103732857230893568861166513834025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt10 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (244149314289235742754446660553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (150942201250000 : Int) * (150942201250000 : Int) * (244149314289235742754446660553361 : Int) = (22783548118195501562500000000 : Int) * 15625278054781481 * 15625278054781481 := rfl
  have hBridge14 : (q11EdgeS000G005082Y * q11EdgeS000G005082Y) = N3.frac (22783548118195501562500000000) (244149314289235742754446660553361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G005082Y ^ 2) = (q11EdgeS000G005082Y * q11EdgeS000G005082Y) := pow_two q11EdgeS000G005082Y
  have hBridge16 : (q11EdgeS000G005082Y ^ 2) = N3.frac (22783548118195501562500000000) (244149314289235742754446660553361) := hBridge15.trans hBridge14
  have hInt17 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244149314289235742754446660553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1007872684134627704175924317846338377361 : Int) * 244149314289235742754446660553361 + (22783548118195501562500000000 : Int) * 6103732857230893568861166513834025000000) * (6103732857230893568861166513834025000000 : Int) = (1008442272837582591714986817846338377361 : Int) * 6103732857230893568861166513834025000000 * 244149314289235742754446660553361 := rfl
  have hBridge21 : ((q11EdgeS000G005082E2U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = N3.frac (1008442272837582591714986817846338377361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G005082E2LogArgument = N3.frac (1008442272837582591714986817846338377361) (6103732857230893568861166513834025000000) := rfl
  have hInt23 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1008442272837582591714986817846338377361 : Int) * 6103732857230893568861166513834025000000 = (1008442272837582591714986817846338377361 : Int) * 6103732857230893568861166513834025000000 := rfl
  have hBridge26 : ((q11EdgeS000G005082E2U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = q11EdgeS000G005082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G005082E2AtanArgument_exact : q11EdgeS000G005082E2U / q11EdgeS000G005082Y = q11EdgeS000G005082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G005082E2U = N3.frac (31747010633044297769) (78126390273907405000) := rfl
  have hBridge2 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (150942201250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31747010633044297769 : Int) * 15625278054781481 * (754711006250000000 : Int) = (31747010633044297769 : Int) * 78126390273907405000 * (150942201250000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G005082E2U / q11EdgeS000G005082Y) = N3.frac (31747010633044297769) (754711006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G005082E2AtanArgument = N3.frac (31747010633044297769) (754711006250000000) := rfl
  have hInt10 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31747010633044297769 : Int) * 754711006250000000 = (31747010633044297769 : Int) * 754711006250000000 := rfl
  have hBridge13 : (q11EdgeS000G005082E2U / q11EdgeS000G005082Y) = q11EdgeS000G005082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G005082E2LogK : Int := -3
def q11EdgeS000G005082E2LogDown : Rat := ((1453266754441 : Rat) / 1099511627776)
def q11EdgeS000G005082E2LogUp : Rat := ((726633377221 : Rat) / 549755813888)
def q11EdgeS000G005082E2LogY : Rat := ((353755126665 : Rat) / 2552778382217)
theorem q11EdgeS000G005082E2LogK_exact : logRed q11EdgeS000G005082E2LogArgument = q11EdgeS000G005082E2LogK := by
  have hBridge1 : q11EdgeS000G005082E2LogArgument = N3.frac (1008442272837582591714986817846338377361) (6103732857230893568861166513834025000000) := rfl
  have hInt2 : (6103732857230893568861166513834025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1355102060783468182047008216767030496241 : Int) * 1008442272837582591714986817846338377361 + (-223886305981506808505678710841940101702 : Int) * 6103732857230893568861166513834025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G005082E2LogArgument.num = (1008442272837582591714986817846338377361 : Int) ∧ q11EdgeS000G005082E2LogArgument.den = (6103732857230893568861166513834025000000 : Nat) := N3.canonical hInt2 (1355102060783468182047008216767030496241) (-223886305981506808505678710841940101702) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1008442272837582591714986817846338377361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1008442272837582591714986817846338377361 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1008442272837582591714986817846338377361 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6103732857230893568861166513834025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6103732857230893568861166513834025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6103732857230893568861166513834025000000 = 132 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (762966607153861696107645814229253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008442272837582591714986817846338377361 : Int) * 8 * (762966607153861696107645814229253125000 : Int) = (1008442272837582591714986817846338377361 : Int) * 6103732857230893568861166513834025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G005082E2LogArgument / pow2z (-3 : Int)) = N3.frac (1008442272837582591714986817846338377361) (762966607153861696107645814229253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (762966607153861696107645814229253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 762966607153861696107645814229253124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (1008442272837582591714986817846338377361 : Int) * 3 ≤ (4 : Int) * 762966607153861696107645814229253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26539610102699009285622803377997367917 rfl
  have hBridge43 : (q11EdgeS000G005082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (762966607153861696107645814229253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 762966607153861696107645814229253124999 rfl
  have hInt46 : (2 : Int) * 762966607153861696107645814229253125000 ≤ (1008442272837582591714986817846338377361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1499393604205024382929668825080508882083 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G005082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (129 : Int) - 132 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G005082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G005082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1008442272837582591714986817846338377361 : Int) - (Nat.log2 6103732857230893568861166513834025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G005082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G005082E2LogDown_exact : rdn (q11EdgeS000G005082E2LogArgument / pow2z q11EdgeS000G005082E2LogK) = q11EdgeS000G005082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G005082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G005082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G005082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G005082E2LogArgument = N3.frac (1008442272837582591714986817846338377361) (6103732857230893568861166513834025000000) := rfl
  have hInt11 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (762966607153861696107645814229253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1008442272837582591714986817846338377361 : Int) * 8 * (762966607153861696107645814229253125000 : Int) = (1008442272837582591714986817846338377361 : Int) * 6103732857230893568861166513834025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G005082E2LogArgument / pow2z q11EdgeS000G005082E2LogK) = N3.frac (1008442272837582591714986817846338377361) (762966607153861696107645814229253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (762966607153861696107645814229253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1453266754441 : Int) * 762966607153861696107645814229253125000 ≤ (1008442272837582591714986817846338377361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 425506463240092534504411045284779054136 rfl
  have hInt19 : (1008442272837582591714986817846338377361 : Int) * 1099511627776 < ((1453266754441 : Int)+1) * 762966607153861696107645814229253125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337460143913769161603234768944474070863 rfl
  have hBridge20 : (rdn (q11EdgeS000G005082E2LogArgument / pow2z q11EdgeS000G005082E2LogK)) = N3.frac (1453266754441) 1099511627776 := root129_rdn_cert (1453266754441 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G005082E2LogDown = N3.frac (1453266754441) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1453266754441 : Int) * 1099511627776 = (1453266754441 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G005082E2LogArgument / pow2z q11EdgeS000G005082E2LogK)) = q11EdgeS000G005082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G005082E2LogUp_exact : rup (q11EdgeS000G005082E2LogArgument / pow2z q11EdgeS000G005082E2LogK) = q11EdgeS000G005082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G005082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G005082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G005082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G005082E2LogArgument = N3.frac (1008442272837582591714986817846338377361) (6103732857230893568861166513834025000000) := rfl
  have hInt18 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (762966607153861696107645814229253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008442272837582591714986817846338377361 : Int) * 8 * (762966607153861696107645814229253125000 : Int) = (1008442272837582591714986817846338377361 : Int) * 6103732857230893568861166513834025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G005082E2LogArgument / pow2z q11EdgeS000G005082E2LogK) = N3.frac (1008442272837582591714986817846338377361) (762966607153861696107645814229253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (762966607153861696107645814229253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1453266754442 : Int)-1) * 762966607153861696107645814229253125000 < (1008442272837582591714986817846338377361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 425506463240092534504411045284779054135 rfl
  have hInt26 : (1008442272837582591714986817846338377361 : Int) * 1099511627776 ≤ (1453266754442 : Int) * 762966607153861696107645814229253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337460143913769161603234768944474070864 rfl
  have hBridge27 : (rup (q11EdgeS000G005082E2LogArgument / pow2z q11EdgeS000G005082E2LogK)) = N3.frac (1453266754442) 1099511627776 := root129_rup_cert (1453266754442 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G005082E2LogUp = N3.frac (726633377221) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1453266754442 : Int) * 549755813888 = (726633377221 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G005082E2LogArgument / pow2z q11EdgeS000G005082E2LogK)) = q11EdgeS000G005082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G005082E2LogY_exact : logCoordinate q11EdgeS000G005082E2LogDown = q11EdgeS000G005082E2LogY := by
  have hBridge1 : q11EdgeS000G005082E2LogDown = N3.frac (1453266754441) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1453266754441 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (353755126665 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G005082E2LogDown - (1 : Rat)) = N3.frac (353755126665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1453266754441 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2552778382217 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G005082E2LogDown + (1 : Rat)) = N3.frac (2552778382217) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (353755126665 : Int) * 1099511627776 * (2552778382217 : Int) = (353755126665 : Int) * 1099511627776 * (2552778382217 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G005082E2LogDown - (1 : Rat)) / (q11EdgeS000G005082E2LogDown + (1 : Rat))) = N3.frac (353755126665) (2552778382217) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G005082E2LogDown = ((q11EdgeS000G005082E2LogDown - (1 : Rat)) / (q11EdgeS000G005082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G005082E2LogDown = N3.frac (353755126665) (2552778382217) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G005082E2LogY = N3.frac (353755126665) (2552778382217) := rfl
  have hInt23 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (353755126665 : Int) * 2552778382217 = (353755126665 : Int) * 2552778382217 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G005082E2LogDown = q11EdgeS000G005082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G005082E2LogH0 : Rat := ((130114954276646933278822151722566202884928378156566611205650619254110053046909499682469410503384000820785914548712753752909764 : Rat) / 129277760355757482387332119451428345699160982537285251378757856399895855629615965653556145080392865079005955370993258547578939)
def q11EdgeS000G005082E2LogH1 : Rat := ((20069744144527604651840283486593486525680603767688835427039947177898727574927052691003890025623989291 : Rat) / 59513959825263684664685297261436188907205563970601839765437442939218356584469113376092502542131673953)
def q11EdgeS000G005082E2LogH2 : Rat := ((3086577100771910579908111472811932941882629940514517092408392107629739226784 : Rat) / 15220936361865628912724913545443762159342095024133246328202914468871544548295)
def q11EdgeS000G005082E2LogH3 : Rat := ((67746391771071376621926417331684946874838703598833 : Rat) / 467137937543755388830162064540362900301685988017131)
def q11EdgeS000G005082E2LogH4 : Rat := ((72809736362634812906386004 : Rat) / 645151069402729930441673811)
def q11EdgeS000G005082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082E2LogP1 : Rat := ((125142689641770194022225 : Rat) / 6516677468714443741835089)
def q11EdgeS000G005082E2LogP2 : Rat := ((15660692770776417011854906461374321123793950625 : Rat) / 42467085231250489893651096776396627300153271637921)
def q11EdgeS000G005082E2LogP3 : Rat := ((1959821214988387280672505445573386668637603733485316620608991802640625 : Rat) / 276744297488465980231362064462613857442583545893331751421871172161300809969)
def q11EdgeS000G005082E2LogP4 : Rat := ((245257298060648729468725099193639932134696934821229046363868738497773342358743461344937890625 : Rat) / 1803453328038293474687433250346551179006229211230358780770831604218738078317245859881590986125202241)
def q11EdgeS000G005082E2LogP5 : Rat := ((30692157933582890851899002641278974659727442765396270629999366158426027026979008620585305488295755037748275869140625 : Rat) / 11752523668705225671575647222857122336287362048844113761705259672717805057237815059414195007308442279909632306453932595234449)
def q11EdgeS000G005082E2LogP6 : Rat := ((3840899194718558517596406134125681230764727503952075599694548253913160583864670697958805929727101176074455601807631415058477950722900390625 : Rat) / 76587406192384557853687397607734904679448109890981086023218877214038644916019747592467508708642705621341756465432620125399958956360578632655449780961)
theorem q11EdgeS000G005082E2LogH6_exact : hsum (q11EdgeS000G005082E2LogY ^ 2) 6 0 = q11EdgeS000G005082E2LogH6 := by
  have hBridge1 : q11EdgeS000G005082E2LogY = N3.frac (353755126665) (2552778382217) := rfl
  have hInt2 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353755126665 : Int) * (353755126665 : Int) * (6516677468714443741835089 : Int) = (125142689641770194022225 : Int) * 2552778382217 * 2552778382217 := rfl
  have hBridge6 : (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) = N3.frac (125142689641770194022225) (6516677468714443741835089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E2LogY ^ 2) = (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) := pow_two q11EdgeS000G005082E2LogY
  have hBridge8 : (q11EdgeS000G005082E2LogY ^ 2) = N3.frac (125142689641770194022225) (6516677468714443741835089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G005082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G005082E2LogH5_exact : hsum (q11EdgeS000G005082E2LogY ^ 2) 5 1 = q11EdgeS000G005082E2LogH5 := by
  have hBridge1 : q11EdgeS000G005082E2LogY = N3.frac (353755126665) (2552778382217) := rfl
  have hInt2 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353755126665 : Int) * (353755126665 : Int) * (6516677468714443741835089 : Int) = (125142689641770194022225 : Int) * 2552778382217 * 2552778382217 := rfl
  have hBridge6 : (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) = N3.frac (125142689641770194022225) (6516677468714443741835089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E2LogY ^ 2) = (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) := pow_two q11EdgeS000G005082E2LogY
  have hBridge8 : (q11EdgeS000G005082E2LogY ^ 2) = N3.frac (125142689641770194022225) (6516677468714443741835089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125142689641770194022225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6516677468714443741835089 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G005082E2LogY ^ 2) * q11EdgeS000G005082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082E2LogY ^ 2) * q11EdgeS000G005082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082E2LogY ^ 2) * q11EdgeS000G005082E2LogH6)) = q11EdgeS000G005082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082E2LogY ^ 2) 5 0 q11EdgeS000G005082E2LogH6 q11EdgeS000G005082E2LogH5 q11EdgeS000G005082E2LogH6_exact hBridge32
theorem q11EdgeS000G005082E2LogH4_exact : hsum (q11EdgeS000G005082E2LogY ^ 2) 4 2 = q11EdgeS000G005082E2LogH4 := by
  have hBridge1 : q11EdgeS000G005082E2LogY = N3.frac (353755126665) (2552778382217) := rfl
  have hInt2 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353755126665 : Int) * (353755126665 : Int) * (6516677468714443741835089 : Int) = (125142689641770194022225 : Int) * 2552778382217 * 2552778382217 := rfl
  have hBridge6 : (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) = N3.frac (125142689641770194022225) (6516677468714443741835089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E2LogY ^ 2) = (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) := pow_two q11EdgeS000G005082E2LogY
  have hBridge8 : (q11EdgeS000G005082E2LogY ^ 2) = N3.frac (125142689641770194022225) (6516677468714443741835089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082E2LogH4 = N3.frac (72809736362634812906386004) (645151069402729930441673811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71683452155858881160185979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125142689641770194022225 : Int) * (1 : Int) * (71683452155858881160185979 : Int) = (125142689641770194022225 : Int) * 6516677468714443741835089 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G005082E2LogY ^ 2) * q11EdgeS000G005082E2LogH5) = N3.frac (125142689641770194022225) (71683452155858881160185979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71683452155858881160185979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (645151069402729930441673811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71683452155858881160185979 + (125142689641770194022225 : Int) * 9) * (645151069402729930441673811 : Int) = (72809736362634812906386004 : Int) * 9 * 71683452155858881160185979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082E2LogY ^ 2) * q11EdgeS000G005082E2LogH5)) = N3.frac (72809736362634812906386004) (645151069402729930441673811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (645151069402729930441673811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (645151069402729930441673811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72809736362634812906386004 : Int) * 645151069402729930441673811 = (72809736362634812906386004 : Int) * 645151069402729930441673811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082E2LogY ^ 2) * q11EdgeS000G005082E2LogH5)) = q11EdgeS000G005082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082E2LogY ^ 2) 4 1 q11EdgeS000G005082E2LogH5 q11EdgeS000G005082E2LogH4 q11EdgeS000G005082E2LogH5_exact hBridge32
theorem q11EdgeS000G005082E2LogH3_exact : hsum (q11EdgeS000G005082E2LogY ^ 2) 3 3 = q11EdgeS000G005082E2LogH3 := by
  have hBridge1 : q11EdgeS000G005082E2LogY = N3.frac (353755126665) (2552778382217) := rfl
  have hInt2 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353755126665 : Int) * (353755126665 : Int) * (6516677468714443741835089 : Int) = (125142689641770194022225 : Int) * 2552778382217 * 2552778382217 := rfl
  have hBridge6 : (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) = N3.frac (125142689641770194022225) (6516677468714443741835089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E2LogY ^ 2) = (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) := pow_two q11EdgeS000G005082E2LogY
  have hBridge8 : (q11EdgeS000G005082E2LogY ^ 2) = N3.frac (125142689641770194022225) (6516677468714443741835089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082E2LogH3 = N3.frac (67746391771071376621926417331684946874838703598833) (467137937543755388830162064540362900301685988017131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082E2LogH4 = N3.frac (72809736362634812906386004) (645151069402729930441673811) := rfl
  have hInt19 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (645151069402729930441673811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (467137937543755388830162064540362900301685988017131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125142689641770194022225 : Int) * (72809736362634812906386004 : Int) * (467137937543755388830162064540362900301685988017131 : Int) = (1012400693392035360474693825918818260312133882100 : Int) * 6516677468714443741835089 * 645151069402729930441673811 := rfl
  have hBridge23 : ((q11EdgeS000G005082E2LogY ^ 2) * q11EdgeS000G005082E2LogH4) = N3.frac (1012400693392035360474693825918818260312133882100) (467137937543755388830162064540362900301685988017131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (467137937543755388830162064540362900301685988017131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (467137937543755388830162064540362900301685988017131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 467137937543755388830162064540362900301685988017131 + (1012400693392035360474693825918818260312133882100 : Int) * 7) * (467137937543755388830162064540362900301685988017131 : Int) = (67746391771071376621926417331684946874838703598833 : Int) * 7 * 467137937543755388830162064540362900301685988017131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082E2LogY ^ 2) * q11EdgeS000G005082E2LogH4)) = N3.frac (67746391771071376621926417331684946874838703598833) (467137937543755388830162064540362900301685988017131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (467137937543755388830162064540362900301685988017131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (467137937543755388830162064540362900301685988017131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67746391771071376621926417331684946874838703598833 : Int) * 467137937543755388830162064540362900301685988017131 = (67746391771071376621926417331684946874838703598833 : Int) * 467137937543755388830162064540362900301685988017131 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082E2LogY ^ 2) * q11EdgeS000G005082E2LogH4)) = q11EdgeS000G005082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082E2LogY ^ 2) 3 2 q11EdgeS000G005082E2LogH4 q11EdgeS000G005082E2LogH3 q11EdgeS000G005082E2LogH4_exact hBridge32
theorem q11EdgeS000G005082E2LogH2_exact : hsum (q11EdgeS000G005082E2LogY ^ 2) 2 4 = q11EdgeS000G005082E2LogH2 := by
  have hBridge1 : q11EdgeS000G005082E2LogY = N3.frac (353755126665) (2552778382217) := rfl
  have hInt2 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353755126665 : Int) * (353755126665 : Int) * (6516677468714443741835089 : Int) = (125142689641770194022225 : Int) * 2552778382217 * 2552778382217 := rfl
  have hBridge6 : (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) = N3.frac (125142689641770194022225) (6516677468714443741835089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E2LogY ^ 2) = (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) := pow_two q11EdgeS000G005082E2LogY
  have hBridge8 : (q11EdgeS000G005082E2LogY ^ 2) = N3.frac (125142689641770194022225) (6516677468714443741835089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082E2LogH2 = N3.frac (3086577100771910579908111472811932941882629940514517092408392107629739226784) (15220936361865628912724913545443762159342095024133246328202914468871544548295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082E2LogH3 = N3.frac (67746391771071376621926417331684946874838703598833) (467137937543755388830162064540362900301685988017131) := rfl
  have hInt19 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (467137937543755388830162064540362900301685988017131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3044187272373125782544982709088752431868419004826649265640582893774308909659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125142689641770194022225 : Int) * (67746391771071376621926417331684946874838703598833 : Int) * (3044187272373125782544982709088752431868419004826649265640582893774308909659 : Int) = (8477965679756959472625752744636102002842187137573565353561842771086063425 : Int) * 6516677468714443741835089 * 467137937543755388830162064540362900301685988017131 := rfl
  have hBridge23 : ((q11EdgeS000G005082E2LogY ^ 2) * q11EdgeS000G005082E2LogH3) = N3.frac (8477965679756959472625752744636102002842187137573565353561842771086063425) (3044187272373125782544982709088752431868419004826649265640582893774308909659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3044187272373125782544982709088752431868419004826649265640582893774308909659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15220936361865628912724913545443762159342095024133246328202914468871544548295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3044187272373125782544982709088752431868419004826649265640582893774308909659 + (8477965679756959472625752744636102002842187137573565353561842771086063425 : Int) * 5) * (15220936361865628912724913545443762159342095024133246328202914468871544548295 : Int) = (3086577100771910579908111472811932941882629940514517092408392107629739226784 : Int) * 5 * 3044187272373125782544982709088752431868419004826649265640582893774308909659 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082E2LogY ^ 2) * q11EdgeS000G005082E2LogH3)) = N3.frac (3086577100771910579908111472811932941882629940514517092408392107629739226784) (15220936361865628912724913545443762159342095024133246328202914468871544548295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15220936361865628912724913545443762159342095024133246328202914468871544548295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15220936361865628912724913545443762159342095024133246328202914468871544548295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3086577100771910579908111472811932941882629940514517092408392107629739226784 : Int) * 15220936361865628912724913545443762159342095024133246328202914468871544548295 = (3086577100771910579908111472811932941882629940514517092408392107629739226784 : Int) * 15220936361865628912724913545443762159342095024133246328202914468871544548295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082E2LogY ^ 2) * q11EdgeS000G005082E2LogH3)) = q11EdgeS000G005082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082E2LogY ^ 2) 2 3 q11EdgeS000G005082E2LogH3 q11EdgeS000G005082E2LogH2 q11EdgeS000G005082E2LogH3_exact hBridge32
theorem q11EdgeS000G005082E2LogH1_exact : hsum (q11EdgeS000G005082E2LogY ^ 2) 1 5 = q11EdgeS000G005082E2LogH1 := by
  have hBridge1 : q11EdgeS000G005082E2LogY = N3.frac (353755126665) (2552778382217) := rfl
  have hInt2 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353755126665 : Int) * (353755126665 : Int) * (6516677468714443741835089 : Int) = (125142689641770194022225 : Int) * 2552778382217 * 2552778382217 := rfl
  have hBridge6 : (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) = N3.frac (125142689641770194022225) (6516677468714443741835089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E2LogY ^ 2) = (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) := pow_two q11EdgeS000G005082E2LogY
  have hBridge8 : (q11EdgeS000G005082E2LogY ^ 2) = N3.frac (125142689641770194022225) (6516677468714443741835089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082E2LogH1 = N3.frac (20069744144527604651840283486593486525680603767688835427039947177898727574927052691003890025623989291) (59513959825263684664685297261436188907205563970601839765437442939218356584469113376092502542131673953) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082E2LogH2 = N3.frac (3086577100771910579908111472811932941882629940514517092408392107629739226784) (15220936361865628912724913545443762159342095024133246328202914468871544548295) := rfl
  have hInt19 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15220936361865628912724913545443762159342095024133246328202914468871544548295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19837986608421228221561765753812062969068521323533946588479147646406118861489704458697500847377224651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125142689641770194022225 : Int) * (3086577100771910579908111472811932941882629940514517092408392107629739226784 : Int) * (19837986608421228221561765753812062969068521323533946588479147646406118861489704458697500847377224651 : Int) = (77252512035458810092839244260474518870694148051629612853599843830869571145782744102129726082254880 : Int) * 6516677468714443741835089 * 15220936361865628912724913545443762159342095024133246328202914468871544548295 := rfl
  have hBridge23 : ((q11EdgeS000G005082E2LogY ^ 2) * q11EdgeS000G005082E2LogH2) = N3.frac (77252512035458810092839244260474518870694148051629612853599843830869571145782744102129726082254880) (19837986608421228221561765753812062969068521323533946588479147646406118861489704458697500847377224651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19837986608421228221561765753812062969068521323533946588479147646406118861489704458697500847377224651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59513959825263684664685297261436188907205563970601839765437442939218356584469113376092502542131673953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19837986608421228221561765753812062969068521323533946588479147646406118861489704458697500847377224651 + (77252512035458810092839244260474518870694148051629612853599843830869571145782744102129726082254880 : Int) * 3) * (59513959825263684664685297261436188907205563970601839765437442939218356584469113376092502542131673953 : Int) = (20069744144527604651840283486593486525680603767688835427039947177898727574927052691003890025623989291 : Int) * 3 * 19837986608421228221561765753812062969068521323533946588479147646406118861489704458697500847377224651 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082E2LogY ^ 2) * q11EdgeS000G005082E2LogH2)) = N3.frac (20069744144527604651840283486593486525680603767688835427039947177898727574927052691003890025623989291) (59513959825263684664685297261436188907205563970601839765437442939218356584469113376092502542131673953) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59513959825263684664685297261436188907205563970601839765437442939218356584469113376092502542131673953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59513959825263684664685297261436188907205563970601839765437442939218356584469113376092502542131673953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20069744144527604651840283486593486525680603767688835427039947177898727574927052691003890025623989291 : Int) * 59513959825263684664685297261436188907205563970601839765437442939218356584469113376092502542131673953 = (20069744144527604651840283486593486525680603767688835427039947177898727574927052691003890025623989291 : Int) * 59513959825263684664685297261436188907205563970601839765437442939218356584469113376092502542131673953 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082E2LogY ^ 2) * q11EdgeS000G005082E2LogH2)) = q11EdgeS000G005082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082E2LogY ^ 2) 1 4 q11EdgeS000G005082E2LogH2 q11EdgeS000G005082E2LogH1 q11EdgeS000G005082E2LogH2_exact hBridge32
theorem q11EdgeS000G005082E2LogH0_exact : hsum (q11EdgeS000G005082E2LogY ^ 2) 0 6 = q11EdgeS000G005082E2LogH0 := by
  have hBridge1 : q11EdgeS000G005082E2LogY = N3.frac (353755126665) (2552778382217) := rfl
  have hInt2 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353755126665 : Int) * (353755126665 : Int) * (6516677468714443741835089 : Int) = (125142689641770194022225 : Int) * 2552778382217 * 2552778382217 := rfl
  have hBridge6 : (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) = N3.frac (125142689641770194022225) (6516677468714443741835089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E2LogY ^ 2) = (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) := pow_two q11EdgeS000G005082E2LogY
  have hBridge8 : (q11EdgeS000G005082E2LogY ^ 2) = N3.frac (125142689641770194022225) (6516677468714443741835089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082E2LogH0 = N3.frac (130114954276646933278822151722566202884928378156566611205650619254110053046909499682469410503384000820785914548712753752909764) (129277760355757482387332119451428345699160982537285251378757856399895855629615965653556145080392865079005955370993258547578939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082E2LogH1 = N3.frac (20069744144527604651840283486593486525680603767688835427039947177898727574927052691003890025623989291) (59513959825263684664685297261436188907205563970601839765437442939218356584469113376092502542131673953) := rfl
  have hInt19 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59513959825263684664685297261436188907205563970601839765437442939218356584469113376092502542131673953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129277760355757482387332119451428345699160982537285251378757856399895855629615965653556145080392865079005955370993258547578939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125142689641770194022225 : Int) * (20069744144527604651840283486593486525680603767688835427039947177898727574927052691003890025623989291 : Int) * (129277760355757482387332119451428345699160982537285251378757856399895855629615965653556145080392865079005955370993258547578939 : Int) = (837193920889450891490032271137857185767395619281359826892762854214197417293534028913265422991135741779959177719495205330825 : Int) * 6516677468714443741835089 * 59513959825263684664685297261436188907205563970601839765437442939218356584469113376092502542131673953 := rfl
  have hBridge23 : ((q11EdgeS000G005082E2LogY ^ 2) * q11EdgeS000G005082E2LogH1) = N3.frac (837193920889450891490032271137857185767395619281359826892762854214197417293534028913265422991135741779959177719495205330825) (129277760355757482387332119451428345699160982537285251378757856399895855629615965653556145080392865079005955370993258547578939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129277760355757482387332119451428345699160982537285251378757856399895855629615965653556145080392865079005955370993258547578939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129277760355757482387332119451428345699160982537285251378757856399895855629615965653556145080392865079005955370993258547578939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129277760355757482387332119451428345699160982537285251378757856399895855629615965653556145080392865079005955370993258547578939 + (837193920889450891490032271137857185767395619281359826892762854214197417293534028913265422991135741779959177719495205330825 : Int) * 1) * (129277760355757482387332119451428345699160982537285251378757856399895855629615965653556145080392865079005955370993258547578939 : Int) = (130114954276646933278822151722566202884928378156566611205650619254110053046909499682469410503384000820785914548712753752909764 : Int) * 1 * 129277760355757482387332119451428345699160982537285251378757856399895855629615965653556145080392865079005955370993258547578939 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082E2LogY ^ 2) * q11EdgeS000G005082E2LogH1)) = N3.frac (130114954276646933278822151722566202884928378156566611205650619254110053046909499682469410503384000820785914548712753752909764) (129277760355757482387332119451428345699160982537285251378757856399895855629615965653556145080392865079005955370993258547578939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129277760355757482387332119451428345699160982537285251378757856399895855629615965653556145080392865079005955370993258547578939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129277760355757482387332119451428345699160982537285251378757856399895855629615965653556145080392865079005955370993258547578939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130114954276646933278822151722566202884928378156566611205650619254110053046909499682469410503384000820785914548712753752909764 : Int) * 129277760355757482387332119451428345699160982537285251378757856399895855629615965653556145080392865079005955370993258547578939 = (130114954276646933278822151722566202884928378156566611205650619254110053046909499682469410503384000820785914548712753752909764 : Int) * 129277760355757482387332119451428345699160982537285251378757856399895855629615965653556145080392865079005955370993258547578939 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082E2LogY ^ 2) * q11EdgeS000G005082E2LogH1)) = q11EdgeS000G005082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082E2LogY ^ 2) 0 5 q11EdgeS000G005082E2LogH1 q11EdgeS000G005082E2LogH0 q11EdgeS000G005082E2LogH1_exact hBridge32
theorem q11EdgeS000G005082E2LogP0_exact : (q11EdgeS000G005082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G005082E2LogP0 := by
  have hBridge1 : q11EdgeS000G005082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G005082E2LogP1_exact : (q11EdgeS000G005082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G005082E2LogP1 := by
  have hBridge1 : q11EdgeS000G005082E2LogP1 = N3.frac (125142689641770194022225) (6516677468714443741835089) := rfl
  have hBridge2 : q11EdgeS000G005082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082E2LogY = N3.frac (353755126665) (2552778382217) := rfl
  have hInt4 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353755126665 : Int) * (353755126665 : Int) * (6516677468714443741835089 : Int) = (125142689641770194022225 : Int) * 2552778382217 * 2552778382217 := rfl
  have hBridge8 : (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) = N3.frac (125142689641770194022225) (6516677468714443741835089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E2LogY ^ 2) = (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) := pow_two q11EdgeS000G005082E2LogY
  have hBridge10 : (q11EdgeS000G005082E2LogY ^ 2) = N3.frac (125142689641770194022225) (6516677468714443741835089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (125142689641770194022225 : Int) * (6516677468714443741835089 : Int) = (125142689641770194022225 : Int) * 1 * 6516677468714443741835089 := rfl
  have hBridge15 : (q11EdgeS000G005082E2LogP0 * (q11EdgeS000G005082E2LogY ^ 2)) = N3.frac (125142689641770194022225) (6516677468714443741835089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125142689641770194022225 : Int) * 6516677468714443741835089 = (125142689641770194022225 : Int) * 6516677468714443741835089 := rfl
  have hBridge19 : (q11EdgeS000G005082E2LogP0 * (q11EdgeS000G005082E2LogY ^ 2)) = q11EdgeS000G005082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E2LogY ^ 2) 0 q11EdgeS000G005082E2LogP0 q11EdgeS000G005082E2LogP1 q11EdgeS000G005082E2LogP0_exact hBridge19
theorem q11EdgeS000G005082E2LogP2_exact : (q11EdgeS000G005082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G005082E2LogP2 := by
  have hBridge1 : q11EdgeS000G005082E2LogP2 = N3.frac (15660692770776417011854906461374321123793950625) (42467085231250489893651096776396627300153271637921) := rfl
  have hBridge2 : q11EdgeS000G005082E2LogP1 = N3.frac (125142689641770194022225) (6516677468714443741835089) := rfl
  have hBridge3 : q11EdgeS000G005082E2LogY = N3.frac (353755126665) (2552778382217) := rfl
  have hInt4 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353755126665 : Int) * (353755126665 : Int) * (6516677468714443741835089 : Int) = (125142689641770194022225 : Int) * 2552778382217 * 2552778382217 := rfl
  have hBridge8 : (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) = N3.frac (125142689641770194022225) (6516677468714443741835089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E2LogY ^ 2) = (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) := pow_two q11EdgeS000G005082E2LogY
  have hBridge10 : (q11EdgeS000G005082E2LogY ^ 2) = N3.frac (125142689641770194022225) (6516677468714443741835089) := hBridge9.trans hBridge8
  have hInt11 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42467085231250489893651096776396627300153271637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125142689641770194022225 : Int) * (125142689641770194022225 : Int) * (42467085231250489893651096776396627300153271637921 : Int) = (15660692770776417011854906461374321123793950625 : Int) * 6516677468714443741835089 * 6516677468714443741835089 := rfl
  have hBridge15 : (q11EdgeS000G005082E2LogP1 * (q11EdgeS000G005082E2LogY ^ 2)) = N3.frac (15660692770776417011854906461374321123793950625) (42467085231250489893651096776396627300153271637921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42467085231250489893651096776396627300153271637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42467085231250489893651096776396627300153271637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15660692770776417011854906461374321123793950625 : Int) * 42467085231250489893651096776396627300153271637921 = (15660692770776417011854906461374321123793950625 : Int) * 42467085231250489893651096776396627300153271637921 := rfl
  have hBridge19 : (q11EdgeS000G005082E2LogP1 * (q11EdgeS000G005082E2LogY ^ 2)) = q11EdgeS000G005082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E2LogY ^ 2) 1 q11EdgeS000G005082E2LogP1 q11EdgeS000G005082E2LogP2 q11EdgeS000G005082E2LogP1_exact hBridge19
theorem q11EdgeS000G005082E2LogP3_exact : (q11EdgeS000G005082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G005082E2LogP3 := by
  have hBridge1 : q11EdgeS000G005082E2LogP3 = N3.frac (1959821214988387280672505445573386668637603733485316620608991802640625) (276744297488465980231362064462613857442583545893331751421871172161300809969) := rfl
  have hBridge2 : q11EdgeS000G005082E2LogP2 = N3.frac (15660692770776417011854906461374321123793950625) (42467085231250489893651096776396627300153271637921) := rfl
  have hBridge3 : q11EdgeS000G005082E2LogY = N3.frac (353755126665) (2552778382217) := rfl
  have hInt4 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353755126665 : Int) * (353755126665 : Int) * (6516677468714443741835089 : Int) = (125142689641770194022225 : Int) * 2552778382217 * 2552778382217 := rfl
  have hBridge8 : (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) = N3.frac (125142689641770194022225) (6516677468714443741835089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E2LogY ^ 2) = (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) := pow_two q11EdgeS000G005082E2LogY
  have hBridge10 : (q11EdgeS000G005082E2LogY ^ 2) = N3.frac (125142689641770194022225) (6516677468714443741835089) := hBridge9.trans hBridge8
  have hInt11 : (42467085231250489893651096776396627300153271637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (276744297488465980231362064462613857442583545893331751421871172161300809969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15660692770776417011854906461374321123793950625 : Int) * (125142689641770194022225 : Int) * (276744297488465980231362064462613857442583545893331751421871172161300809969 : Int) = (1959821214988387280672505445573386668637603733485316620608991802640625 : Int) * 42467085231250489893651096776396627300153271637921 * 6516677468714443741835089 := rfl
  have hBridge15 : (q11EdgeS000G005082E2LogP2 * (q11EdgeS000G005082E2LogY ^ 2)) = N3.frac (1959821214988387280672505445573386668637603733485316620608991802640625) (276744297488465980231362064462613857442583545893331751421871172161300809969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (276744297488465980231362064462613857442583545893331751421871172161300809969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (276744297488465980231362064462613857442583545893331751421871172161300809969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1959821214988387280672505445573386668637603733485316620608991802640625 : Int) * 276744297488465980231362064462613857442583545893331751421871172161300809969 = (1959821214988387280672505445573386668637603733485316620608991802640625 : Int) * 276744297488465980231362064462613857442583545893331751421871172161300809969 := rfl
  have hBridge19 : (q11EdgeS000G005082E2LogP2 * (q11EdgeS000G005082E2LogY ^ 2)) = q11EdgeS000G005082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E2LogY ^ 2) 2 q11EdgeS000G005082E2LogP2 q11EdgeS000G005082E2LogP3 q11EdgeS000G005082E2LogP2_exact hBridge19
theorem q11EdgeS000G005082E2LogP4_exact : (q11EdgeS000G005082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G005082E2LogP4 := by
  have hBridge1 : q11EdgeS000G005082E2LogP4 = N3.frac (245257298060648729468725099193639932134696934821229046363868738497773342358743461344937890625) (1803453328038293474687433250346551179006229211230358780770831604218738078317245859881590986125202241) := rfl
  have hBridge2 : q11EdgeS000G005082E2LogP3 = N3.frac (1959821214988387280672505445573386668637603733485316620608991802640625) (276744297488465980231362064462613857442583545893331751421871172161300809969) := rfl
  have hBridge3 : q11EdgeS000G005082E2LogY = N3.frac (353755126665) (2552778382217) := rfl
  have hInt4 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353755126665 : Int) * (353755126665 : Int) * (6516677468714443741835089 : Int) = (125142689641770194022225 : Int) * 2552778382217 * 2552778382217 := rfl
  have hBridge8 : (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) = N3.frac (125142689641770194022225) (6516677468714443741835089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E2LogY ^ 2) = (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) := pow_two q11EdgeS000G005082E2LogY
  have hBridge10 : (q11EdgeS000G005082E2LogY ^ 2) = N3.frac (125142689641770194022225) (6516677468714443741835089) := hBridge9.trans hBridge8
  have hInt11 : (276744297488465980231362064462613857442583545893331751421871172161300809969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1803453328038293474687433250346551179006229211230358780770831604218738078317245859881590986125202241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1959821214988387280672505445573386668637603733485316620608991802640625 : Int) * (125142689641770194022225 : Int) * (1803453328038293474687433250346551179006229211230358780770831604218738078317245859881590986125202241 : Int) = (245257298060648729468725099193639932134696934821229046363868738497773342358743461344937890625 : Int) * 276744297488465980231362064462613857442583545893331751421871172161300809969 * 6516677468714443741835089 := rfl
  have hBridge15 : (q11EdgeS000G005082E2LogP3 * (q11EdgeS000G005082E2LogY ^ 2)) = N3.frac (245257298060648729468725099193639932134696934821229046363868738497773342358743461344937890625) (1803453328038293474687433250346551179006229211230358780770831604218738078317245859881590986125202241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1803453328038293474687433250346551179006229211230358780770831604218738078317245859881590986125202241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1803453328038293474687433250346551179006229211230358780770831604218738078317245859881590986125202241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245257298060648729468725099193639932134696934821229046363868738497773342358743461344937890625 : Int) * 1803453328038293474687433250346551179006229211230358780770831604218738078317245859881590986125202241 = (245257298060648729468725099193639932134696934821229046363868738497773342358743461344937890625 : Int) * 1803453328038293474687433250346551179006229211230358780770831604218738078317245859881590986125202241 := rfl
  have hBridge19 : (q11EdgeS000G005082E2LogP3 * (q11EdgeS000G005082E2LogY ^ 2)) = q11EdgeS000G005082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E2LogY ^ 2) 3 q11EdgeS000G005082E2LogP3 q11EdgeS000G005082E2LogP4 q11EdgeS000G005082E2LogP3_exact hBridge19
theorem q11EdgeS000G005082E2LogP5_exact : (q11EdgeS000G005082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G005082E2LogP5 := by
  have hBridge1 : q11EdgeS000G005082E2LogP5 = N3.frac (30692157933582890851899002641278974659727442765396270629999366158426027026979008620585305488295755037748275869140625) (11752523668705225671575647222857122336287362048844113761705259672717805057237815059414195007308442279909632306453932595234449) := rfl
  have hBridge2 : q11EdgeS000G005082E2LogP4 = N3.frac (245257298060648729468725099193639932134696934821229046363868738497773342358743461344937890625) (1803453328038293474687433250346551179006229211230358780770831604218738078317245859881590986125202241) := rfl
  have hBridge3 : q11EdgeS000G005082E2LogY = N3.frac (353755126665) (2552778382217) := rfl
  have hInt4 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353755126665 : Int) * (353755126665 : Int) * (6516677468714443741835089 : Int) = (125142689641770194022225 : Int) * 2552778382217 * 2552778382217 := rfl
  have hBridge8 : (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) = N3.frac (125142689641770194022225) (6516677468714443741835089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E2LogY ^ 2) = (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) := pow_two q11EdgeS000G005082E2LogY
  have hBridge10 : (q11EdgeS000G005082E2LogY ^ 2) = N3.frac (125142689641770194022225) (6516677468714443741835089) := hBridge9.trans hBridge8
  have hInt11 : (1803453328038293474687433250346551179006229211230358780770831604218738078317245859881590986125202241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11752523668705225671575647222857122336287362048844113761705259672717805057237815059414195007308442279909632306453932595234449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (245257298060648729468725099193639932134696934821229046363868738497773342358743461344937890625 : Int) * (125142689641770194022225 : Int) * (11752523668705225671575647222857122336287362048844113761705259672717805057237815059414195007308442279909632306453932595234449 : Int) = (30692157933582890851899002641278974659727442765396270629999366158426027026979008620585305488295755037748275869140625 : Int) * 1803453328038293474687433250346551179006229211230358780770831604218738078317245859881590986125202241 * 6516677468714443741835089 := rfl
  have hBridge15 : (q11EdgeS000G005082E2LogP4 * (q11EdgeS000G005082E2LogY ^ 2)) = N3.frac (30692157933582890851899002641278974659727442765396270629999366158426027026979008620585305488295755037748275869140625) (11752523668705225671575647222857122336287362048844113761705259672717805057237815059414195007308442279909632306453932595234449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11752523668705225671575647222857122336287362048844113761705259672717805057237815059414195007308442279909632306453932595234449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11752523668705225671575647222857122336287362048844113761705259672717805057237815059414195007308442279909632306453932595234449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30692157933582890851899002641278974659727442765396270629999366158426027026979008620585305488295755037748275869140625 : Int) * 11752523668705225671575647222857122336287362048844113761705259672717805057237815059414195007308442279909632306453932595234449 = (30692157933582890851899002641278974659727442765396270629999366158426027026979008620585305488295755037748275869140625 : Int) * 11752523668705225671575647222857122336287362048844113761705259672717805057237815059414195007308442279909632306453932595234449 := rfl
  have hBridge19 : (q11EdgeS000G005082E2LogP4 * (q11EdgeS000G005082E2LogY ^ 2)) = q11EdgeS000G005082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E2LogY ^ 2) 4 q11EdgeS000G005082E2LogP4 q11EdgeS000G005082E2LogP5 q11EdgeS000G005082E2LogP4_exact hBridge19
theorem q11EdgeS000G005082E2LogP6_exact : (q11EdgeS000G005082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G005082E2LogP6 := by
  have hBridge1 : q11EdgeS000G005082E2LogP6 = N3.frac (3840899194718558517596406134125681230764727503952075599694548253913160583864670697958805929727101176074455601807631415058477950722900390625) (76587406192384557853687397607734904679448109890981086023218877214038644916019747592467508708642705621341756465432620125399958956360578632655449780961) := rfl
  have hBridge2 : q11EdgeS000G005082E2LogP5 = N3.frac (30692157933582890851899002641278974659727442765396270629999366158426027026979008620585305488295755037748275869140625) (11752523668705225671575647222857122336287362048844113761705259672717805057237815059414195007308442279909632306453932595234449) := rfl
  have hBridge3 : q11EdgeS000G005082E2LogY = N3.frac (353755126665) (2552778382217) := rfl
  have hInt4 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353755126665 : Int) * (353755126665 : Int) * (6516677468714443741835089 : Int) = (125142689641770194022225 : Int) * 2552778382217 * 2552778382217 := rfl
  have hBridge8 : (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) = N3.frac (125142689641770194022225) (6516677468714443741835089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E2LogY ^ 2) = (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) := pow_two q11EdgeS000G005082E2LogY
  have hBridge10 : (q11EdgeS000G005082E2LogY ^ 2) = N3.frac (125142689641770194022225) (6516677468714443741835089) := hBridge9.trans hBridge8
  have hInt11 : (11752523668705225671575647222857122336287362048844113761705259672717805057237815059414195007308442279909632306453932595234449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76587406192384557853687397607734904679448109890981086023218877214038644916019747592467508708642705621341756465432620125399958956360578632655449780961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30692157933582890851899002641278974659727442765396270629999366158426027026979008620585305488295755037748275869140625 : Int) * (125142689641770194022225 : Int) * (76587406192384557853687397607734904679448109890981086023218877214038644916019747592467508708642705621341756465432620125399958956360578632655449780961 : Int) = (3840899194718558517596406134125681230764727503952075599694548253913160583864670697958805929727101176074455601807631415058477950722900390625 : Int) * 11752523668705225671575647222857122336287362048844113761705259672717805057237815059414195007308442279909632306453932595234449 * 6516677468714443741835089 := rfl
  have hBridge15 : (q11EdgeS000G005082E2LogP5 * (q11EdgeS000G005082E2LogY ^ 2)) = N3.frac (3840899194718558517596406134125681230764727503952075599694548253913160583864670697958805929727101176074455601807631415058477950722900390625) (76587406192384557853687397607734904679448109890981086023218877214038644916019747592467508708642705621341756465432620125399958956360578632655449780961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76587406192384557853687397607734904679448109890981086023218877214038644916019747592467508708642705621341756465432620125399958956360578632655449780961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (76587406192384557853687397607734904679448109890981086023218877214038644916019747592467508708642705621341756465432620125399958956360578632655449780961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3840899194718558517596406134125681230764727503952075599694548253913160583864670697958805929727101176074455601807631415058477950722900390625 : Int) * 76587406192384557853687397607734904679448109890981086023218877214038644916019747592467508708642705621341756465432620125399958956360578632655449780961 = (3840899194718558517596406134125681230764727503952075599694548253913160583864670697958805929727101176074455601807631415058477950722900390625 : Int) * 76587406192384557853687397607734904679448109890981086023218877214038644916019747592467508708642705621341756465432620125399958956360578632655449780961 := rfl
  have hBridge19 : (q11EdgeS000G005082E2LogP5 * (q11EdgeS000G005082E2LogY ^ 2)) = q11EdgeS000G005082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E2LogY ^ 2) 5 q11EdgeS000G005082E2LogP5 q11EdgeS000G005082E2LogP6 q11EdgeS000G005082E2LogP5_exact hBridge19
def q11EdgeS000G005082E2LogPositive : QI := ⟨((-989831874873 : Rat) / 549755813888), ((-1979663749713 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G005082E2LogPositive_exact : logPos q11EdgeS000G005082E2LogArgument q11EdgeS000G005082E2LogK = q11EdgeS000G005082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G005082E2LogArgument q11EdgeS000G005082E2LogK q11EdgeS000G005082E2LogDown q11EdgeS000G005082E2LogUp q11EdgeS000G005082E2LogY q11EdgeS000G005082E2LogH0 q11EdgeS000G005082E2LogP6 q11EdgeS000G005082E2LogPositive
    q11EdgeS000G005082E2LogDown_exact q11EdgeS000G005082E2LogUp_exact q11EdgeS000G005082E2LogY_exact q11EdgeS000G005082E2LogH0_exact q11EdgeS000G005082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082E2LogDown = N3.frac (1453266754441) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G005082E2LogUp = N3.frac (726633377221) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G005082E2LogY = N3.frac (353755126665) (2552778382217) := rfl
  have hBridge7 : q11EdgeS000G005082E2LogH0 = N3.frac (130114954276646933278822151722566202884928378156566611205650619254110053046909499682469410503384000820785914548712753752909764) (129277760355757482387332119451428345699160982537285251378757856399895855629615965653556145080392865079005955370993258547578939) := rfl
  have hBridge8 : q11EdgeS000G005082E2LogP6 = N3.frac (3840899194718558517596406134125681230764727503952075599694548253913160583864670697958805929727101176074455601807631415058477950722900390625) (76587406192384557853687397607734904679448109890981086023218877214038644916019747592467508708642705621341756465432620125399958956360578632655449780961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1453266754441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1453266754440 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G005082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2552778382217 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2552778382216 rfl
  have hInt15 : (0 : Int) * 2552778382217 ≤ (353755126665 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 353755126665 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G005082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129277760355757482387332119451428345699160982537285251378757856399895855629615965653556145080392865079005955370993258547578939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (330017471937607604270326558867899049843800782775779231897719649379504942141454036754079293131304241523174376642472672603501771022521327763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353755126665 : Int) * (130114954276646933278822151722566202884928378156566611205650619254110053046909499682469410503384000820785914548712753752909764 : Int) * (330017471937607604270326558867899049843800782775779231897719649379504942141454036754079293131304241523174376642472672603501771022521327763 : Int) = (46028832131145919333533534044624255040405926834229240748564743177973389637459339246963743592612488621491585166027746516561547676135257060 : Int) * 2552778382217 * 129277760355757482387332119451428345699160982537285251378757856399895855629615965653556145080392865079005955370993258547578939 := rfl
  have hBridge21 : (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogH0) = N3.frac (46028832131145919333533534044624255040405926834229240748564743177973389637459339246963743592612488621491585166027746516561547676135257060) (330017471937607604270326558867899049843800782775779231897719649379504942141454036754079293131304241523174376642472672603501771022521327763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (330017471937607604270326558867899049843800782775779231897719649379504942141454036754079293131304241523174376642472672603501771022521327763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (330017471937607604270326558867899049843800782775779231897719649379504942141454036754079293131304241523174376642472672603501771022521327763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (46028832131145919333533534044624255040405926834229240748564743177973389637459339246963743592612488621491585166027746516561547676135257060 : Int) * (330017471937607604270326558867899049843800782775779231897719649379504942141454036754079293131304241523174376642472672603501771022521327763 : Int) = (92057664262291838667067068089248510080811853668458481497129486355946779274918678493927487185224977242983170332055493033123095352270514120 : Int) * 1 * 330017471937607604270326558867899049843800782775779231897719649379504942141454036754079293131304241523174376642472672603501771022521327763 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogH0)) = N3.frac (92057664262291838667067068089248510080811853668458481497129486355946779274918678493927487185224977242983170332055493033123095352270514120) (330017471937607604270326558867899049843800782775779231897719649379504942141454036754079293131304241523174376642472672603501771022521327763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (76587406192384557853687397607734904679448109890981086023218877214038644916019747592467508708642705621341756465432620125399958956360578632655449780961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (195510674877991699463268956653114345933404248935897133017298395473348736009635803085923887496385284861926580858696284086738022894696357623984197018610108587570537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353755126665 : Int) * (3840899194718558517596406134125681230764727503952075599694548253913160583864670697958805929727101176074455601807631415058477950722900390625 : Int) * (195510674877991699463268956653114345933404248935897133017298395473348736009635803085923887496385284861926580858696284086738022894696357623984197018610108587570537 : Int) = (1358737781135160167418531283326413342818589272974775791859600752873004704255531937974931348622763765425489508888377454197645055840089256001724853515625 : Int) * 2552778382217 * 76587406192384557853687397607734904679448109890981086023218877214038644916019747592467508708642705621341756465432620125399958956360578632655449780961 := rfl
  have hBridge31 : (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogP6) = N3.frac (1358737781135160167418531283326413342818589272974775791859600752873004704255531937974931348622763765425489508888377454197645055840089256001724853515625) (195510674877991699463268956653114345933404248935897133017298395473348736009635803085923887496385284861926580858696284086738022894696357623984197018610108587570537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2552778382217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (353755126665 : Int) * (353755126665 : Int) * (6516677468714443741835089 : Int) = (125142689641770194022225 : Int) * 2552778382217 * 2552778382217 := rfl
  have hBridge36 : (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) = N3.frac (125142689641770194022225) (6516677468714443741835089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G005082E2LogY ^ 2) = (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogY) := pow_two q11EdgeS000G005082E2LogY
  have hBridge38 : (q11EdgeS000G005082E2LogY ^ 2) = N3.frac (125142689641770194022225) (6516677468714443741835089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6516677468714443741835089 - (125142689641770194022225 : Int) * 1) * (6516677468714443741835089 : Int) = (6391534779072673547812864 : Int) * 1 * 6516677468714443741835089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G005082E2LogY ^ 2)) = N3.frac (6391534779072673547812864) (6516677468714443741835089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (195510674877991699463268956653114345933404248935897133017298395473348736009635803085923887496385284861926580858696284086738022894696357623984197018610108587570537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6516677468714443741835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (191756195417350823752236304390650553568776043363317437418009542887453222289890833806028474368156825128068862662866144648543463922028414866421279522648869266522112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6391534779072673547812864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1358737781135160167418531283326413342818589272974775791859600752873004704255531937974931348622763765425489508888377454197645055840089256001724853515625 : Int) * 6516677468714443741835089 * (191756195417350823752236304390650553568776043363317437418009542887453222289890833806028474368156825128068862662866144648543463922028414866421279522648869266522112 : Int) = (1358737781135160167418531283326413342818589272974775791859600752873004704255531937974931348622763765425489508888377454197645055840089256001724853515625 : Int) * 195510674877991699463268956653114345933404248935897133017298395473348736009635803085923887496385284861926580858696284086738022894696357623984197018610108587570537 * (6391534779072673547812864 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogP6) / ((1 : Rat) - (q11EdgeS000G005082E2LogY ^ 2))) = N3.frac (1358737781135160167418531283326413342818589272974775791859600752873004704255531937974931348622763765425489508888377454197645055840089256001724853515625) (191756195417350823752236304390650553568776043363317437418009542887453222289890833806028474368156825128068862662866144648543463922028414866421279522648869266522112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (191756195417350823752236304390650553568776043363317437418009542887453222289890833806028474368156825128068862662866144648543463922028414866421279522648869266522112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (95878097708675411876118152195325276784388021681658718709004771443726611144945416903014237184078412564034431331433072324271731961014207433210639761324434633261056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1358737781135160167418531283326413342818589272974775791859600752873004704255531937974931348622763765425489508888377454197645055840089256001724853515625 : Int) * (95878097708675411876118152195325276784388021681658718709004771443726611144945416903014237184078412564034431331433072324271731961014207433210639761324434633261056 : Int) = (1358737781135160167418531283326413342818589272974775791859600752873004704255531937974931348622763765425489508888377454197645055840089256001724853515625 : Int) * 1 * 191756195417350823752236304390650553568776043363317437418009542887453222289890833806028474368156825128068862662866144648543463922028414866421279522648869266522112 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogP6) / ((1 : Rat) - (q11EdgeS000G005082E2LogY ^ 2)))) = N3.frac (1358737781135160167418531283326413342818589272974775791859600752873004704255531937974931348622763765425489508888377454197645055840089256001724853515625) (95878097708675411876118152195325276784388021681658718709004771443726611144945416903014237184078412564034431331433072324271731961014207433210639761324434633261056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G005082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G005082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G005082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G005082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((726633377221 : Int) * 1099511627776 - (1453266754441 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G005082E2LogUp - q11EdgeS000G005082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1453266754441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1453266754441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1453266754441 : Int) = (1 : Int) * 1099511627776 * (1453266754441 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G005082E2LogUp - q11EdgeS000G005082E2LogDown) / q11EdgeS000G005082E2LogDown) = N3.frac (1) (1453266754441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (330017471937607604270326558867899049843800782775779231897719649379504942141454036754079293131304241523174376642472672603501771022521327763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (95878097708675411876118152195325276784388021681658718709004771443726611144945416903014237184078412564034431331433072324271731961014207433210639761324434633261056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1054659074795429530637299674148578044628268238498245905799052485880992722594399585933156609024862538204378744645763795566989051571156281765317037374568780965871616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((92057664262291838667067068089248510080811853668458481497129486355946779274918678493927487185224977242983170332055493033123095352270514120 : Int) * 95878097708675411876118152195325276784388021681658718709004771443726611144945416903014237184078412564034431331433072324271731961014207433210639761324434633261056 - (1358737781135160167418531283326413342818589272974775791859600752873004704255531937974931348622763765425489508888377454197645055840089256001724853515625 : Int) * 330017471937607604270326558867899049843800782775779231897719649379504942141454036754079293131304241523174376642472672603501771022521327763) * (1054659074795429530637299674148578044628268238498245905799052485880992722594399585933156609024862538204378744645763795566989051571156281765317037374568780965871616 : Int) = (294194881391370795484374445701388174496731488381369455372523459891258350920465226143704961652113796224072441041112738417315035594084428250726950196502028026147965 : Int) * 330017471937607604270326558867899049843800782775779231897719649379504942141454036754079293131304241523174376642472672603501771022521327763 * 95878097708675411876118152195325276784388021681658718709004771443726611144945416903014237184078412564034431331433072324271731961014207433210639761324434633261056 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogP6) / ((1 : Rat) - (q11EdgeS000G005082E2LogY ^ 2))))) = N3.frac (294194881391370795484374445701388174496731488381369455372523459891258350920465226143704961652113796224072441041112738417315035594084428250726950196502028026147965) (1054659074795429530637299674148578044628268238498245905799052485880992722594399585933156609024862538204378744645763795566989051571156281765317037374568780965871616) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G005082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1054659074795429530637299674148578044628268238498245905799052485880992722594399585933156609024862538204378744645763795566989051571156281765317037374568780965871616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (502900636098589673346185528826035520853170508622286751651312106075760232255172532049730591309005040266217586825258157523626828942850247271212118804249182208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((294194881391370795484374445701388174496731488381369455372523459891258350920465226143704961652113796224072441041112738417315035594084428250726950196502028026147965 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 1054659074795429530637299674148578044628268238498245905799052485880992722594399585933156609024862538204378744645763795566989051571156281765317037374568780965871616) * (502900636098589673346185528826035520853170508622286751651312106075760232255172532049730591309005040266217586825258157523626828942850247271212118804249182208000000000000000000000 : Int) = (-905469422840054787905699897244635092618280254233742481740550776485752004191202871007386446980257812321464846657583327289654592944755341324761494780184437733724954073001285914207 : Int) * 1054659074795429530637299674148578044628268238498245905799052485880992722594399585933156609024862538204378744645763795566989051571156281765317037374568780965871616 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogP6) / ((1 : Rat) - (q11EdgeS000G005082E2LogY ^ 2))))) + ((q11EdgeS000G005082E2LogK : Rat) * L2.hi)) = N3.frac (-905469422840054787905699897244635092618280254233742481740550776485752004191202871007386446980257812321464846657583327289654592944755341324761494780184437733724954073001285914207) (502900636098589673346185528826035520853170508622286751651312106075760232255172532049730591309005040266217586825258157523626828942850247271212118804249182208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (330017471937607604270326558867899049843800782775779231897719649379504942141454036754079293131304241523174376642472672603501771022521327763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (95878097708675411876118152195325276784388021681658718709004771443726611144945416903014237184078412564034431331433072324271731961014207433210639761324434633261056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1054659074795429530637299674148578044628268238498245905799052485880992722594399585933156609024862538204378744645763795566989051571156281765317037374568780965871616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((92057664262291838667067068089248510080811853668458481497129486355946779274918678493927487185224977242983170332055493033123095352270514120 : Int) * 95878097708675411876118152195325276784388021681658718709004771443726611144945416903014237184078412564034431331433072324271731961014207433210639761324434633261056 + (1358737781135160167418531283326413342818589272974775791859600752873004704255531937974931348622763765425489508888377454197645055840089256001724853515625 : Int) * 330017471937607604270326558867899049843800782775779231897719649379504942141454036754079293131304241523174376642472672603501771022521327763) * (1054659074795429530637299674148578044628268238498245905799052485880992722594399585933156609024862538204378744645763795566989051571156281765317037374568780965871616 : Int) = (294194881421263026669347969384595862729912581923378419377968527312169567483671329637326664287562285893773243880473507612859339586432619479208913828539974803491715 : Int) * 330017471937607604270326558867899049843800782775779231897719649379504942141454036754079293131304241523174376642472672603501771022521327763 * 95878097708675411876118152195325276784388021681658718709004771443726611144945416903014237184078412564034431331433072324271731961014207433210639761324434633261056 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogP6) / ((1 : Rat) - (q11EdgeS000G005082E2LogY ^ 2))))) = N3.frac (294194881421263026669347969384595862729912581923378419377968527312169567483671329637326664287562285893773243880473507612859339586432619479208913828539974803491715) (1054659074795429530637299674148578044628268238498245905799052485880992722594399585933156609024862538204378744645763795566989051571156281765317037374568780965871616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1054659074795429530637299674148578044628268238498245905799052485880992722594399585933156609024862538204378744645763795566989051571156281765317037374568780965871616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1453266754441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1054659074795429530637299674148578044628268238498245905799052485880992722594399585933156609024862538204378744645763795566989051571156281765317037374568780965871616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((294194881421263026669347969384595862729912581923378419377968527312169567483671329637326664287562285893773243880473507612859339586432619479208913828539974803491715 : Int) * 1453266754441 + (1 : Int) * 1054659074795429530637299674148578044628268238498245905799052485880992722594399585933156609024862538204378744645763795566989051571156281765317037374568780965871616) * (1054659074795429530637299674148578044628268238498245905799052485880992722594399585933156609024862538204378744645763795566989051571156281765317037374568780965871616 : Int) = (294194881421988742764877248059960707536864438667472421692393447325950920910134848571940637941960213603771195445871584629837058070096366183398256334628720704981891 : Int) * 1054659074795429530637299674148578044628268238498245905799052485880992722594399585933156609024862538204378744645763795566989051571156281765317037374568780965871616 * 1453266754441 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogP6) / ((1 : Rat) - (q11EdgeS000G005082E2LogY ^ 2))))) + ((q11EdgeS000G005082E2LogUp - q11EdgeS000G005082E2LogDown) / q11EdgeS000G005082E2LogDown)) = N3.frac (294194881421988742764877248059960707536864438667472421692393447325950920910134848571940637941960213603771195445871584629837058070096366183398256334628720704981891) (1054659074795429530637299674148578044628268238498245905799052485880992722594399585933156609024862538204378744645763795566989051571156281765317037374568780965871616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G005082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1054659074795429530637299674148578044628268238498245905799052485880992722594399585933156609024862538204378744645763795566989051571156281765317037374568780965871616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (502900636098589673346185528826035520853170508622286751651312106075760232255172532049730591309005040266217586825258157523626828942850247271212118804249182208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((294194881421988742764877248059960707536864438667472421692393447325950920910134848571940637941960213603771195445871584629837058070096366183398256334628720704981891 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 1054659074795429530637299674148578044628268238498245905799052485880992722594399585933156609024862538204378744645763795566989051571156281765317037374568780965871616) * (502900636098589673346185528826035520853170508622286751651312106075760232255172532049730591309005040266217586825258157523626828942850247271212118804249182208000000000000000000000 : Int) = (-905469422825455012932943139707289768277438555916906744295790076188307037060986854292394565391498573059123240406899812777051234337487375378863308433729740351689757238378089148833 : Int) * 1054659074795429530637299674148578044628268238498245905799052485880992722594399585933156609024862538204378744645763795566989051571156281765317037374568780965871616 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogP6) / ((1 : Rat) - (q11EdgeS000G005082E2LogY ^ 2))))) + ((q11EdgeS000G005082E2LogUp - q11EdgeS000G005082E2LogDown) / q11EdgeS000G005082E2LogDown)) + ((q11EdgeS000G005082E2LogK : Rat) * L2.lo)) = N3.frac (-905469422825455012932943139707289768277438555916906744295790076188307037060986854292394565391498573059123240406899812777051234337487375378863308433729740351689757238378089148833) (502900636098589673346185528826035520853170508622286751651312106075760232255172532049730591309005040266217586825258157523626828942850247271212118804249182208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (502900636098589673346185528826035520853170508622286751651312106075760232255172532049730591309005040266217586825258157523626828942850247271212118804249182208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1979663749746 : Int) * 502900636098589673346185528826035520853170508622286751651312106075760232255172532049730591309005040266217586825258157523626828942850247271212118804249182208000000000000000000000 ≤ (-905469422840054787905699897244635092618280254233742481740550776485752004191202871007386446980257812321464846657583327289654592944755341324761494780184437733724954073001285914207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 318768135524383153546784555719862045596903476339439454274079544178869660974996501126369628119503089580214705091946041127611067812095969850055365932027014491514990729081145786368 rfl
  have hInt114 : (-905469422840054787905699897244635092618280254233742481740550776485752004191202871007386446980257812321464846657583327289654592944755341324761494780184437733724954073001285914207 : Int) * 1099511627776 < ((-1979663749746 : Int)+1) * 502900636098589673346185528826035520853170508622286751651312106075760232255172532049730591309005040266217586825258157523626828942850247271212118804249182208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184132500574206519799400973106173475256267032282847297377232561896890571280176030923360963189501950686002881733312116396015761130754277421156752872222167716485009270918854213631 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogP6) / ((1 : Rat) - (q11EdgeS000G005082E2LogY ^ 2))))) + ((q11EdgeS000G005082E2LogK : Rat) * L2.hi))) = N3.frac (-1979663749746) 1099511627776 := root129_rdn_cert (-1979663749746 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (502900636098589673346185528826035520853170508622286751651312106075760232255172532049730591309005040266217586825258157523626828942850247271212118804249182208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1979663749713 : Int)-1) * 502900636098589673346185528826035520853170508622286751651312106075760232255172532049730591309005040266217586825258157523626828942850247271212118804249182208000000000000000000000 < (-905469422825455012932943139707289768277438555916906744295790076188307037060986854292394565391498573059123240406899812777051234337487375378863308433729740351689757238378089148833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278570125828602140459162309108255332575828263924455868269495332877170121617023463816706891728010787120739281044723090093414083035938477327850169359058195196628741834185839214591 rfl
  have hInt118 : (-905469422825455012932943139707289768277438555916906744295790076188307037060986854292394565391498573059123240406899812777051234337487375378863308433729740351689757238378089148833 : Int) * 1099511627776 ≤ (-1979663749713 : Int) * 502900636098589673346185528826035520853170508622286751651312106075760232255172532049730591309005040266217586825258157523626828942850247271212118804249182208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224330510269987532887023219717780188277342244697830883381816773198590110638149068233023699580994253145478305780535067430212745906911769943361949445190987011371258165814160785408 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogP6) / ((1 : Rat) - (q11EdgeS000G005082E2LogY ^ 2))))) + ((q11EdgeS000G005082E2LogUp - q11EdgeS000G005082E2LogDown) / q11EdgeS000G005082E2LogDown)) + ((q11EdgeS000G005082E2LogK : Rat) * L2.lo))) = N3.frac (-1979663749713) 1099511627776 := root129_rup_cert (-1979663749713 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G005082E2LogPositive.lo = N3.frac (-989831874873) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G005082E2LogPositive.hi = N3.frac (-1979663749713) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1979663749746 : Int) * 549755813888 = (-989831874873 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogP6) / ((1 : Rat) - (q11EdgeS000G005082E2LogY ^ 2))))) + ((q11EdgeS000G005082E2LogK : Rat) * L2.hi))) = q11EdgeS000G005082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1979663749713 : Int) * 1099511627776 = (-1979663749713 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082E2LogY * q11EdgeS000G005082E2LogP6) / ((1 : Rat) - (q11EdgeS000G005082E2LogY ^ 2))))) + ((q11EdgeS000G005082E2LogUp - q11EdgeS000G005082E2LogDown) / q11EdgeS000G005082E2LogDown)) + ((q11EdgeS000G005082E2LogK : Rat) * L2.lo))) = q11EdgeS000G005082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G005082E2LogValue : QI := ⟨((-989831874873 : Rat) / 549755813888), ((-1979663749713 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G005082E2LogValue_exact : logI q11EdgeS000G005082E2LogArgument = q11EdgeS000G005082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G005082E2LogArgument q11EdgeS000G005082E2LogK q11EdgeS000G005082E2LogPositive q11EdgeS000G005082E2LogValue q11EdgeS000G005082E2LogK_exact q11EdgeS000G005082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082E2LogArgument = N3.frac (1008442272837582591714986817846338377361) (6103732857230893568861166513834025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6103732857230893568861166513834025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103732857230893568861166513834024999999 rfl
  have hInt7 : (0 : Int) * 6103732857230893568861166513834025000000 < (1008442272837582591714986817846338377361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008442272837582591714986817846338377360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G005082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082E2LogPositive.lo = N3.frac (-989831874873) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G005082E2LogPositive.hi = N3.frac (-1979663749713) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G005082E2LogValue.lo = N3.frac (-989831874873) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G005082E2LogValue.hi = N3.frac (-1979663749713) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-989831874873 : Int) * 549755813888 = (-989831874873 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G005082E2LogPositive.lo = q11EdgeS000G005082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1979663749713 : Int) * 1099511627776 = (-1979663749713 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G005082E2LogPositive.hi = q11EdgeS000G005082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G005082E2AtanMagnitude : Rat := ((31747010633044297769 : Rat) / 754711006250000000)
def q11EdgeS000G005082E2AtanReduced : Rat := ((754711006250000000 : Rat) / 31747010633044297769)
def q11EdgeS000G005082E2AtanRatio : Rat := ((754711006250000000 : Rat) / 31747010633044297769)
def q11EdgeS000G005082E2AtanDown : Rat := ((13069160063 : Rat) / 549755813888)
def q11EdgeS000G005082E2AtanUp : Rat := ((26138320127 : Rat) / 1099511627776)
def q11EdgeS000G005082E2AtanIndex : Nat := 0
theorem q11EdgeS000G005082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G005082E2AtanArgument = q11EdgeS000G005082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G005082E2AtanArgument = N3.frac (31747010633044297769) (754711006250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (0 : Int) * 754711006250000000 ≤ (31747010633044297769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31747010633044297769 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G005082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G005082E2AtanMagnitude = N3.frac (31747010633044297769) (754711006250000000) := rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31747010633044297769 : Int) * 754711006250000000 = (31747010633044297769 : Int) * 754711006250000000 := rfl
  have hBridge11 : q11EdgeS000G005082E2AtanArgument = q11EdgeS000G005082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G005082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G005082E2AtanMagnitude = q11EdgeS000G005082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G005082E2AtanMagnitude = N3.frac (31747010633044297769) (754711006250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (1 : Int) * 754711006250000000 < (31747010633044297769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30992299626794297768 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G005082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31747010633044297769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31747010633044297769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 754711006250000000 * (31747010633044297769 : Int) = (754711006250000000 : Int) * 1 * (31747010633044297769 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G005082E2AtanMagnitude) = N3.frac (754711006250000000) (31747010633044297769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G005082E2AtanReduced = N3.frac (754711006250000000) (31747010633044297769) := rfl
  have hInt14 : (31747010633044297769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31747010633044297769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (754711006250000000 : Int) * 31747010633044297769 = (754711006250000000 : Int) * 31747010633044297769 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G005082E2AtanMagnitude) = q11EdgeS000G005082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G005082E2AtanIndex_exact : atIdx q11EdgeS000G005082E2AtanReduced = q11EdgeS000G005082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G005082E2AtanReduced = N3.frac (754711006250000000) (31747010633044297769) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (31747010633044297769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31747010633044297768 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (754711006250000000 : Int) * 8 < (1 : Int) * 31747010633044297769 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25709322583044297768 rfl
  have hBridge13 : q11EdgeS000G005082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G005082E2AtanIndex]
theorem q11EdgeS000G005082E2AtanRatio_exact : (q11EdgeS000G005082E2AtanReduced - (q11EdgeS000G005082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G005082E2AtanReduced * ((q11EdgeS000G005082E2AtanIndex : Rat) / 4)) = q11EdgeS000G005082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G005082E2AtanReduced = N3.frac (754711006250000000) (31747010633044297769) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G005082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G005082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G005082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G005082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31747010633044297769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31747010633044297769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((754711006250000000 : Int) * 1 - (0 : Int) * 31747010633044297769) * (31747010633044297769 : Int) = (754711006250000000 : Int) * 31747010633044297769 * 1 := rfl
  have hBridge16 : (q11EdgeS000G005082E2AtanReduced - ((q11EdgeS000G005082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (754711006250000000) (31747010633044297769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31747010633044297769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (754711006250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 31747010633044297769 * 1 := rfl
  have hBridge22 : (q11EdgeS000G005082E2AtanReduced * ((q11EdgeS000G005082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G005082E2AtanReduced * ((q11EdgeS000G005082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31747010633044297769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31747010633044297769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (754711006250000000 : Int) * 1 * (31747010633044297769 : Int) = (754711006250000000 : Int) * 31747010633044297769 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082E2AtanReduced - ((q11EdgeS000G005082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082E2AtanReduced * ((q11EdgeS000G005082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (754711006250000000) (31747010633044297769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G005082E2AtanRatio = N3.frac (754711006250000000) (31747010633044297769) := rfl
  have hInt35 : (31747010633044297769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (31747010633044297769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (754711006250000000 : Int) * 31747010633044297769 = (754711006250000000 : Int) * 31747010633044297769 := rfl
  have hBridge38 : ((q11EdgeS000G005082E2AtanReduced - ((q11EdgeS000G005082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082E2AtanReduced * ((q11EdgeS000G005082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G005082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G005082E2AtanDown_exact : rdn q11EdgeS000G005082E2AtanRatio = q11EdgeS000G005082E2AtanDown := by
  have hBridge1 : q11EdgeS000G005082E2AtanRatio = N3.frac (754711006250000000) (31747010633044297769) := rfl
  have hInt2 : 0 < (31747010633044297769 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26138320126 : Int) * 31747010633044297769 ≤ (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12362640575010401106 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 < ((26138320126 : Int)+1) * 31747010633044297769 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19384370058033896662 rfl
  have hBridge5 : (rdn q11EdgeS000G005082E2AtanRatio) = N3.frac (26138320126) 1099511627776 := root129_rdn_cert (26138320126 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082E2AtanDown = N3.frac (13069160063) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26138320126 : Int) * 549755813888 = (13069160063 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G005082E2AtanRatio) = q11EdgeS000G005082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G005082E2AtanUp_exact : rup q11EdgeS000G005082E2AtanRatio = q11EdgeS000G005082E2AtanUp := by
  have hBridge1 : q11EdgeS000G005082E2AtanRatio = N3.frac (754711006250000000) (31747010633044297769) := rfl
  have hInt2 : 0 < (31747010633044297769 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26138320127 : Int)-1) * 31747010633044297769 < (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12362640575010401105 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 ≤ (26138320127 : Int) * 31747010633044297769 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19384370058033896663 rfl
  have hBridge5 : (rup q11EdgeS000G005082E2AtanRatio) = N3.frac (26138320127) 1099511627776 := root129_rup_cert (26138320127 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082E2AtanUp = N3.frac (26138320127) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26138320127 : Int) * 1099511627776 = (26138320127 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G005082E2AtanRatio) = q11EdgeS000G005082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G005082E2AtanH0 : Rat := ((8736143428701092606068831963187633810669213971642295695880968657317613893204145837932554150751201772775401655451903699397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G005082E2AtanH1 : Rat := ((9633706337635083835833499940467546000102643641069130894062520877961517705194590705273054410458427 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G005082E2AtanH2 : Rat := ((19123921375866349531250567636177562737206341640669608042223810243605482437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G005082E2AtanH3 : Rat := ((9039068323192593068500133484633971685928182364735 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G005082E2AtanH4 : Rat := ((3323008777437459402966263 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G005082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082E2AtanP1 : Rat := ((170802944752314163969 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G005082E2AtanP2 : Rat := ((29173645936062084603584450780375417832961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G005082E2AtanP3 : Rat := ((4982944635040786869385458752536201660626001136147108406782209 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G005082E2AtanP4 : Rat := ((851101617202711784582103221581384912432416087721910442889706870868465133298027521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G005082E2AtanP5 : Rat := ((145370662501680019188639024575533887824300017305647940199160621447422026561539917703153542177868590849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G005082E2AtanP6 : Rat := ((24829737235881760648967098444642383888626619605422111895483342544867653626921007720176958004077146760524847874909558919681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G005082E2AtanH6_exact : hsum (-q11EdgeS000G005082E2AtanDown ^ 2) 6 0 = q11EdgeS000G005082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G005082E2AtanDown = N3.frac (13069160063) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13069160063 : Int) * (13069160063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170802944752314163969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E2AtanDown ^ 2) = (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) := pow_two q11EdgeS000G005082E2AtanDown
  have hBridge8 : (q11EdgeS000G005082E2AtanDown ^ 2) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082E2AtanDown ^ 2)) = N3.frac (-170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G005082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G005082E2AtanH5_exact : hsum (-q11EdgeS000G005082E2AtanDown ^ 2) 5 1 = q11EdgeS000G005082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G005082E2AtanDown = N3.frac (13069160063) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13069160063 : Int) * (13069160063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170802944752314163969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E2AtanDown ^ 2) = (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) := pow_two q11EdgeS000G005082E2AtanDown
  have hBridge8 : (q11EdgeS000G005082E2AtanDown ^ 2) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082E2AtanDown ^ 2)) = N3.frac (-170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-170802944752314163969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082E2AtanDown ^ 2)) * q11EdgeS000G005082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082E2AtanDown ^ 2)) * q11EdgeS000G005082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082E2AtanDown ^ 2)) * q11EdgeS000G005082E2AtanH6)) = q11EdgeS000G005082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082E2AtanDown ^ 2) 5 0 q11EdgeS000G005082E2AtanH6 q11EdgeS000G005082E2AtanH5 q11EdgeS000G005082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_43482bdd818818f7 : q11EdgeS000G005082E2AtanH4 = N3.frac (3323008777437459402966263) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G005082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E2AtanH4_exact : hsum (-q11EdgeS000G005082E2AtanDown ^ 2) 4 2 = q11EdgeS000G005082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G005082E2AtanDown = N3.frac (13069160063) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13069160063 : Int) * (13069160063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170802944752314163969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E2AtanDown ^ 2) = (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) := pow_two q11EdgeS000G005082E2AtanDown
  have hBridge8 : (q11EdgeS000G005082E2AtanDown ^ 2) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082E2AtanDown ^ 2)) = N3.frac (-170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082E2AtanH4 = N3.frac (3323008777437459402966263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_43482bdd818818f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-170802944752314163969 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-170802944752314163969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082E2AtanDown ^ 2)) * q11EdgeS000G005082E2AtanH5) = N3.frac (-170802944752314163969) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-170802944752314163969 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323008777437459402966263 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082E2AtanDown ^ 2)) * q11EdgeS000G005082E2AtanH5)) = N3.frac (3323008777437459402966263) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323008777437459402966263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323008777437459402966263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082E2AtanDown ^ 2)) * q11EdgeS000G005082E2AtanH5)) = q11EdgeS000G005082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082E2AtanDown ^ 2) 4 1 q11EdgeS000G005082E2AtanH5 q11EdgeS000G005082E2AtanH4 q11EdgeS000G005082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6c1af9d23b47dde4 : q11EdgeS000G005082E2AtanH3 = N3.frac (9039068323192593068500133484633971685928182364735) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G005082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E2AtanH3_exact : hsum (-q11EdgeS000G005082E2AtanDown ^ 2) 3 3 = q11EdgeS000G005082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G005082E2AtanDown = N3.frac (13069160063) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13069160063 : Int) * (13069160063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170802944752314163969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E2AtanDown ^ 2) = (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) := pow_two q11EdgeS000G005082E2AtanDown
  have hBridge8 : (q11EdgeS000G005082E2AtanDown ^ 2) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082E2AtanDown ^ 2)) = N3.frac (-170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082E2AtanH3 = N3.frac (9039068323192593068500133484633971685928182364735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6c1af9d23b47dde4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082E2AtanH4 = N3.frac (3323008777437459402966263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_43482bdd818818f7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-170802944752314163969 : Int) * (3323008777437459402966263 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-567579684624105412166631114004214027557177847 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082E2AtanDown ^ 2)) * q11EdgeS000G005082E2AtanH4) = N3.frac (-567579684624105412166631114004214027557177847) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-567579684624105412166631114004214027557177847 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9039068323192593068500133484633971685928182364735 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082E2AtanDown ^ 2)) * q11EdgeS000G005082E2AtanH4)) = N3.frac (9039068323192593068500133484633971685928182364735) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9039068323192593068500133484633971685928182364735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9039068323192593068500133484633971685928182364735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082E2AtanDown ^ 2)) * q11EdgeS000G005082E2AtanH4)) = q11EdgeS000G005082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082E2AtanDown ^ 2) 3 2 q11EdgeS000G005082E2AtanH4 q11EdgeS000G005082E2AtanH3 q11EdgeS000G005082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a1d224c10aa7923e : q11EdgeS000G005082E2AtanH2 = N3.frac (19123921375866349531250567636177562737206341640669608042223810243605482437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G005082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E2AtanH2_exact : hsum (-q11EdgeS000G005082E2AtanDown ^ 2) 2 4 = q11EdgeS000G005082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G005082E2AtanDown = N3.frac (13069160063) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13069160063 : Int) * (13069160063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170802944752314163969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E2AtanDown ^ 2) = (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) := pow_two q11EdgeS000G005082E2AtanDown
  have hBridge8 : (q11EdgeS000G005082E2AtanDown ^ 2) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082E2AtanDown ^ 2)) = N3.frac (-170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082E2AtanH2 = N3.frac (19123921375866349531250567636177562737206341640669608042223810243605482437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a1d224c10aa7923e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082E2AtanH3 = N3.frac (9039068323192593068500133484633971685928182364735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6c1af9d23b47dde4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-170802944752314163969 : Int) * (9039068323192593068500133484633971685928182364735 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1543899487418657503715122810870363397626486037340697737341380953233215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082E2AtanDown ^ 2)) * q11EdgeS000G005082E2AtanH3) = N3.frac (-1543899487418657503715122810870363397626486037340697737341380953233215) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1543899487418657503715122810870363397626486037340697737341380953233215 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19123921375866349531250567636177562737206341640669608042223810243605482437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082E2AtanDown ^ 2)) * q11EdgeS000G005082E2AtanH3)) = N3.frac (19123921375866349531250567636177562737206341640669608042223810243605482437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19123921375866349531250567636177562737206341640669608042223810243605482437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19123921375866349531250567636177562737206341640669608042223810243605482437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082E2AtanDown ^ 2)) * q11EdgeS000G005082E2AtanH3)) = q11EdgeS000G005082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082E2AtanDown ^ 2) 2 3 q11EdgeS000G005082E2AtanH3 q11EdgeS000G005082E2AtanH2 q11EdgeS000G005082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_edbb7e66551a13fb : q11EdgeS000G005082E2AtanH1 = N3.frac (9633706337635083835833499940467546000102643641069130894062520877961517705194590705273054410458427) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G005082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E2AtanH1_exact : hsum (-q11EdgeS000G005082E2AtanDown ^ 2) 1 5 = q11EdgeS000G005082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G005082E2AtanDown = N3.frac (13069160063) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13069160063 : Int) * (13069160063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170802944752314163969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E2AtanDown ^ 2) = (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) := pow_two q11EdgeS000G005082E2AtanDown
  have hBridge8 : (q11EdgeS000G005082E2AtanDown ^ 2) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082E2AtanDown ^ 2)) = N3.frac (-170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082E2AtanH1 = N3.frac (9633706337635083835833499940467546000102643641069130894062520877961517705194590705273054410458427) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_edbb7e66551a13fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082E2AtanH2 = N3.frac (19123921375866349531250567636177562737206341640669608042223810243605482437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a1d224c10aa7923e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-170802944752314163969 : Int) * (19123921375866349531250567636177562737206341640669608042223810243605482437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-3266422086209699972164397914612954452527153157173595346983251080137698229783651275856567712453 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082E2AtanDown ^ 2)) * q11EdgeS000G005082E2AtanH2) = N3.frac (-3266422086209699972164397914612954452527153157173595346983251080137698229783651275856567712453) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-3266422086209699972164397914612954452527153157173595346983251080137698229783651275856567712453 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9633706337635083835833499940467546000102643641069130894062520877961517705194590705273054410458427 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082E2AtanDown ^ 2)) * q11EdgeS000G005082E2AtanH2)) = N3.frac (9633706337635083835833499940467546000102643641069130894062520877961517705194590705273054410458427) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9633706337635083835833499940467546000102643641069130894062520877961517705194590705273054410458427 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9633706337635083835833499940467546000102643641069130894062520877961517705194590705273054410458427 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082E2AtanDown ^ 2)) * q11EdgeS000G005082E2AtanH2)) = q11EdgeS000G005082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082E2AtanDown ^ 2) 1 4 q11EdgeS000G005082E2AtanH2 q11EdgeS000G005082E2AtanH1 q11EdgeS000G005082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1baa4a59a72d35a8 : q11EdgeS000G005082E2AtanH0 = N3.frac (8736143428701092606068831963187633810669213971642295695880968657317613893204145837932554150751201772775401655451903699397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G005082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E2AtanH0_exact : hsum (-q11EdgeS000G005082E2AtanDown ^ 2) 0 6 = q11EdgeS000G005082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G005082E2AtanDown = N3.frac (13069160063) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13069160063 : Int) * (13069160063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170802944752314163969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082E2AtanDown ^ 2) = (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) := pow_two q11EdgeS000G005082E2AtanDown
  have hBridge8 : (q11EdgeS000G005082E2AtanDown ^ 2) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082E2AtanDown ^ 2)) = N3.frac (-170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082E2AtanH0 = N3.frac (8736143428701092606068831963187633810669213971642295695880968657317613893204145837932554150751201772775401655451903699397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1baa4a59a72d35a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082E2AtanH1 = N3.frac (9633706337635083835833499940467546000102643641069130894062520877961517705194590705273054410458427) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_edbb7e66551a13fb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-170802944752314163969 : Int) * (9633706337635083835833499940467546000102643641069130894062520877961517705194590705273054410458427 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1645465411347104046167969420213986745269008976121757203244888007917366843075587254673533932077119729876167678535816763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082E2AtanDown ^ 2)) * q11EdgeS000G005082E2AtanH1) = N3.frac (-1645465411347104046167969420213986745269008976121757203244888007917366843075587254673533932077119729876167678535816763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1645465411347104046167969420213986745269008976121757203244888007917366843075587254673533932077119729876167678535816763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736143428701092606068831963187633810669213971642295695880968657317613893204145837932554150751201772775401655451903699397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082E2AtanDown ^ 2)) * q11EdgeS000G005082E2AtanH1)) = N3.frac (8736143428701092606068831963187633810669213971642295695880968657317613893204145837932554150751201772775401655451903699397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736143428701092606068831963187633810669213971642295695880968657317613893204145837932554150751201772775401655451903699397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736143428701092606068831963187633810669213971642295695880968657317613893204145837932554150751201772775401655451903699397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082E2AtanDown ^ 2)) * q11EdgeS000G005082E2AtanH1)) = q11EdgeS000G005082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082E2AtanDown ^ 2) 0 5 q11EdgeS000G005082E2AtanH1 q11EdgeS000G005082E2AtanH0 q11EdgeS000G005082E2AtanH1_exact hBridge33
theorem q11EdgeS000G005082E2AtanP0_exact : (q11EdgeS000G005082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G005082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G005082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_917a173fa91e96af : q11EdgeS000G005082E2AtanP1 = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G005082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E2AtanP1_exact : (q11EdgeS000G005082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G005082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G005082E2AtanP1 = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_917a173fa91e96af
  have hBridge2 : q11EdgeS000G005082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082E2AtanDown = N3.frac (13069160063) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13069160063 : Int) * (13069160063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170802944752314163969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E2AtanDown ^ 2) = (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) := pow_two q11EdgeS000G005082E2AtanDown
  have hBridge10 : (q11EdgeS000G005082E2AtanDown ^ 2) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (170802944752314163969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170802944752314163969 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082E2AtanP0 * (q11EdgeS000G005082E2AtanDown ^ 2)) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (170802944752314163969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (170802944752314163969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082E2AtanP0 * (q11EdgeS000G005082E2AtanDown ^ 2)) = q11EdgeS000G005082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E2AtanDown ^ 2) 0 q11EdgeS000G005082E2AtanP0 q11EdgeS000G005082E2AtanP1 q11EdgeS000G005082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_97cfb353df6963a7 : q11EdgeS000G005082E2AtanP2 = N3.frac (29173645936062084603584450780375417832961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G005082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E2AtanP2_exact : (q11EdgeS000G005082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G005082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G005082E2AtanP2 = N3.frac (29173645936062084603584450780375417832961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_97cfb353df6963a7
  have hBridge2 : q11EdgeS000G005082E2AtanP1 = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_917a173fa91e96af
  have hBridge3 : q11EdgeS000G005082E2AtanDown = N3.frac (13069160063) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13069160063 : Int) * (13069160063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170802944752314163969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E2AtanDown ^ 2) = (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) := pow_two q11EdgeS000G005082E2AtanDown
  have hBridge10 : (q11EdgeS000G005082E2AtanDown ^ 2) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (170802944752314163969 : Int) * (170802944752314163969 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (29173645936062084603584450780375417832961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082E2AtanP1 * (q11EdgeS000G005082E2AtanDown ^ 2)) = N3.frac (29173645936062084603584450780375417832961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29173645936062084603584450780375417832961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (29173645936062084603584450780375417832961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082E2AtanP1 * (q11EdgeS000G005082E2AtanDown ^ 2)) = q11EdgeS000G005082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E2AtanDown ^ 2) 1 q11EdgeS000G005082E2AtanP1 q11EdgeS000G005082E2AtanP2 q11EdgeS000G005082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7eaaa7934b62c179 : q11EdgeS000G005082E2AtanP3 = N3.frac (4982944635040786869385458752536201660626001136147108406782209) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G005082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E2AtanP3_exact : (q11EdgeS000G005082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G005082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G005082E2AtanP3 = N3.frac (4982944635040786869385458752536201660626001136147108406782209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7eaaa7934b62c179
  have hBridge2 : q11EdgeS000G005082E2AtanP2 = N3.frac (29173645936062084603584450780375417832961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_97cfb353df6963a7
  have hBridge3 : q11EdgeS000G005082E2AtanDown = N3.frac (13069160063) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13069160063 : Int) * (13069160063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170802944752314163969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E2AtanDown ^ 2) = (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) := pow_two q11EdgeS000G005082E2AtanDown
  have hBridge10 : (q11EdgeS000G005082E2AtanDown ^ 2) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29173645936062084603584450780375417832961 : Int) * (170802944752314163969 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4982944635040786869385458752536201660626001136147108406782209 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082E2AtanP2 * (q11EdgeS000G005082E2AtanDown ^ 2)) = N3.frac (4982944635040786869385458752536201660626001136147108406782209) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4982944635040786869385458752536201660626001136147108406782209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4982944635040786869385458752536201660626001136147108406782209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082E2AtanP2 * (q11EdgeS000G005082E2AtanDown ^ 2)) = q11EdgeS000G005082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E2AtanDown ^ 2) 2 q11EdgeS000G005082E2AtanP2 q11EdgeS000G005082E2AtanP3 q11EdgeS000G005082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_401101f625111105 : q11EdgeS000G005082E2AtanP4 = N3.frac (851101617202711784582103221581384912432416087721910442889706870868465133298027521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G005082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E2AtanP4_exact : (q11EdgeS000G005082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G005082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G005082E2AtanP4 = N3.frac (851101617202711784582103221581384912432416087721910442889706870868465133298027521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_401101f625111105
  have hBridge2 : q11EdgeS000G005082E2AtanP3 = N3.frac (4982944635040786869385458752536201660626001136147108406782209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7eaaa7934b62c179
  have hBridge3 : q11EdgeS000G005082E2AtanDown = N3.frac (13069160063) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13069160063 : Int) * (13069160063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170802944752314163969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E2AtanDown ^ 2) = (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) := pow_two q11EdgeS000G005082E2AtanDown
  have hBridge10 : (q11EdgeS000G005082E2AtanDown ^ 2) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4982944635040786869385458752536201660626001136147108406782209 : Int) * (170802944752314163969 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (851101617202711784582103221581384912432416087721910442889706870868465133298027521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082E2AtanP3 * (q11EdgeS000G005082E2AtanDown ^ 2)) = N3.frac (851101617202711784582103221581384912432416087721910442889706870868465133298027521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (851101617202711784582103221581384912432416087721910442889706870868465133298027521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (851101617202711784582103221581384912432416087721910442889706870868465133298027521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082E2AtanP3 * (q11EdgeS000G005082E2AtanDown ^ 2)) = q11EdgeS000G005082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E2AtanDown ^ 2) 3 q11EdgeS000G005082E2AtanP3 q11EdgeS000G005082E2AtanP4 q11EdgeS000G005082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_446513273380b6a3 : q11EdgeS000G005082E2AtanP5 = N3.frac (145370662501680019188639024575533887824300017305647940199160621447422026561539917703153542177868590849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G005082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E2AtanP5_exact : (q11EdgeS000G005082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G005082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G005082E2AtanP5 = N3.frac (145370662501680019188639024575533887824300017305647940199160621447422026561539917703153542177868590849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_446513273380b6a3
  have hBridge2 : q11EdgeS000G005082E2AtanP4 = N3.frac (851101617202711784582103221581384912432416087721910442889706870868465133298027521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_401101f625111105
  have hBridge3 : q11EdgeS000G005082E2AtanDown = N3.frac (13069160063) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13069160063 : Int) * (13069160063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170802944752314163969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E2AtanDown ^ 2) = (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) := pow_two q11EdgeS000G005082E2AtanDown
  have hBridge10 : (q11EdgeS000G005082E2AtanDown ^ 2) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (851101617202711784582103221581384912432416087721910442889706870868465133298027521 : Int) * (170802944752314163969 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (145370662501680019188639024575533887824300017305647940199160621447422026561539917703153542177868590849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082E2AtanP4 * (q11EdgeS000G005082E2AtanDown ^ 2)) = N3.frac (145370662501680019188639024575533887824300017305647940199160621447422026561539917703153542177868590849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (145370662501680019188639024575533887824300017305647940199160621447422026561539917703153542177868590849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (145370662501680019188639024575533887824300017305647940199160621447422026561539917703153542177868590849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082E2AtanP4 * (q11EdgeS000G005082E2AtanDown ^ 2)) = q11EdgeS000G005082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E2AtanDown ^ 2) 4 q11EdgeS000G005082E2AtanP4 q11EdgeS000G005082E2AtanP5 q11EdgeS000G005082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c39bdad32ea6d496 : q11EdgeS000G005082E2AtanP6 = N3.frac (24829737235881760648967098444642383888626619605422111895483342544867653626921007720176958004077146760524847874909558919681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G005082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E2AtanP6_exact : (q11EdgeS000G005082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G005082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G005082E2AtanP6 = N3.frac (24829737235881760648967098444642383888626619605422111895483342544867653626921007720176958004077146760524847874909558919681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c39bdad32ea6d496
  have hBridge2 : q11EdgeS000G005082E2AtanP5 = N3.frac (145370662501680019188639024575533887824300017305647940199160621447422026561539917703153542177868590849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_446513273380b6a3
  have hBridge3 : q11EdgeS000G005082E2AtanDown = N3.frac (13069160063) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13069160063 : Int) * (13069160063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (170802944752314163969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082E2AtanDown ^ 2) = (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanDown) := pow_two q11EdgeS000G005082E2AtanDown
  have hBridge10 : (q11EdgeS000G005082E2AtanDown ^ 2) = N3.frac (170802944752314163969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (145370662501680019188639024575533887824300017305647940199160621447422026561539917703153542177868590849 : Int) * (170802944752314163969 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (24829737235881760648967098444642383888626619605422111895483342544867653626921007720176958004077146760524847874909558919681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082E2AtanP5 * (q11EdgeS000G005082E2AtanDown ^ 2)) = N3.frac (24829737235881760648967098444642383888626619605422111895483342544867653626921007720176958004077146760524847874909558919681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24829737235881760648967098444642383888626619605422111895483342544867653626921007720176958004077146760524847874909558919681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (24829737235881760648967098444642383888626619605422111895483342544867653626921007720176958004077146760524847874909558919681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082E2AtanP5 * (q11EdgeS000G005082E2AtanDown ^ 2)) = q11EdgeS000G005082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082E2AtanDown ^ 2) 5 q11EdgeS000G005082E2AtanP5 q11EdgeS000G005082E2AtanP6 q11EdgeS000G005082E2AtanP5_exact hBridge19
def q11EdgeS000G005082E2AtanSeries : QI := ⟨((448590886897784904885449378221927569584519156205584349037897708994063522854762261024686006302721675146563055708585112600521045026509103424511061840812485897 : Rat) / (45045 * 2 ^ 507)), ((448590886914950330113404228453014330309559868992659667544068288807146325748910844523223859396610894281585800810928505526681107771221021404154121740474995447 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G005082E2AtanShifted : QI := ⟨((448590886897784904885449378221927569584519156205584349037897708994063522854762261024686006302721675146563055708585112600521045026509103424511061840812485897 : Rat) / (45045 * 2 ^ 507)), ((448590886914950330113404228453014330309559868992659667544068288807146325748910844523223859396610894281585800810928505526681107771221021404154121740474995447 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G005082E2AtanPositive : QI := ⟨((556907015333451952748336708359044946566774637848667265444799291407276222831869264046016535828766725838114939431501835924499746094078751768435262801974337254651273675101221 : Rat) / (859165191650390625 * 2 ^ 507)), ((556907015333779357253538482448629355431125470900710776052434669482495360197157130518091190886362556773456613510252225380139233261133662843164296889063351887243585485712347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G005082E2AtanValue : QI := ⟨((1700975428315 : Rat) / 1099511627776), ((1700975428317 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dd8113fffa295a3e : q11EdgeS000G005082E2AtanSeries.lo = N3.frac (448590886897784904885449378221927569584519156205584349037897708994063522854762261024686006302721675146563055708585112600521045026509103424511061840812485897) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G005082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5c08be0c0990d66 : q11EdgeS000G005082E2AtanSeries.hi = N3.frac (448590886914950330113404228453014330309559868992659667544068288807146325748910844523223859396610894281585800810928505526681107771221021404154121740474995447) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G005082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E2AtanSeries_exact : atser q11EdgeS000G005082E2AtanRatio = q11EdgeS000G005082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G005082E2AtanRatio q11EdgeS000G005082E2AtanDown q11EdgeS000G005082E2AtanUp q11EdgeS000G005082E2AtanH0 q11EdgeS000G005082E2AtanP6 q11EdgeS000G005082E2AtanSeries
    q11EdgeS000G005082E2AtanDown_exact q11EdgeS000G005082E2AtanUp_exact q11EdgeS000G005082E2AtanH0_exact q11EdgeS000G005082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082E2AtanDown = N3.frac (13069160063) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G005082E2AtanUp = N3.frac (26138320127) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G005082E2AtanH0 = N3.frac (8736143428701092606068831963187633810669213971642295695880968657317613893204145837932554150751201772775401655451903699397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1baa4a59a72d35a8
  have hBridge7 : q11EdgeS000G005082E2AtanP6 = N3.frac (24829737235881760648967098444642383888626619605422111895483342544867653626921007720176958004077146760524847874909558919681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c39bdad32ea6d496
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (13069160063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13069160063 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G005082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13069160063 : Int) * (8736143428701092606068831963187633810669213971642295695880968657317613893204145837932554150751201772775401655451903699397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (114174056803020207451699370122349709973866594541789105430244349177970092199517569891135807194582487658011079984216106045481229582011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanH0) = N3.frac (114174056803020207451699370122349709973866594541789105430244349177970092199517569891135807194582487658011079984216106045481229582011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13069160063 : Int) * (24829737235881760648967098444642383888626619605422111895483342544867653626921007720176958004077146760524847874909558919681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (324503810257969916863605765193709659834353656865875483041568130469133124401473135752251378839713237613641166765918427170040349899903 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanP6) = N3.frac (324503810257969916863605765193709659834353656865875483041568130469133124401473135752251378839713237613641166765918427170040349899903) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (324503810257969916863605765193709659834353656865875483041568130469133124401473135752251378839713237613641166765918427170040349899903 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (324503810257969916863605765193709659834353656865875483041568130469133124401473135752251378839713237613641166765918427170040349899903 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanP6) / (13 : Rat)) = N3.frac (324503810257969916863605765193709659834353656865875483041568130469133124401473135752251378839713237613641166765918427170040349899903) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((114174056803020207451699370122349709973866594541789105430244349177970092199517569891135807194582487658011079984216106045481229582011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (324503810257969916863605765193709659834353656865875483041568130469133124401473135752251378839713237613641166765918427170040349899903 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (448590886897784904885449378221927569584519156205584349037897708994063522854762261024686006302721675146563055708585112600521045026509103424511061840812485897 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanH0) - ((q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanP6) / (13 : Rat))) = N3.frac (448590886897784904885449378221927569584519156205584349037897708994063522854762261024686006302721675146563055708585112600521045026509103424511061840812485897) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((114174056803020207451699370122349709973866594541789105430244349177970092199517569891135807194582487658011079984216106045481229582011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (324503810257969916863605765193709659834353656865875483041568130469133124401473135752251378839713237613641166765918427170040349899903 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (448590886897784904887698189627015301108383944158376756980549779836144039952240328168837098854823883977326157763944325337183578312196918124799441465618813687 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanH0) + ((q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanP6) / (13 : Rat))) = N3.frac (448590886897784904887698189627015301108383944158376756980549779836144039952240328168837098854823883977326157763944325337183578312196918124799441465618813687) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26138320127 : Int) * 549755813888 - (13069160063 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G005082E2AtanUp - q11EdgeS000G005082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((448590886897784904887698189627015301108383944158376756980549779836144039952240328168837098854823883977326157763944325337183578312196918124799441465618813687 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (448590886914950330113404228453014330309559868992659667544068288807146325748910844523223859396610894281585800810928505526681107771221021404154121740474995447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanH0) + ((q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G005082E2AtanUp - q11EdgeS000G005082E2AtanDown)) = N3.frac (448590886914950330113404228453014330309559868992659667544068288807146325748910844523223859396610894281585800810928505526681107771221021404154121740474995447) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G005082E2AtanSeries.lo = N3.frac (448590886897784904885449378221927569584519156205584349037897708994063522854762261024686006302721675146563055708585112600521045026509103424511061840812485897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd8113fffa295a3e
  have hBridge52 : q11EdgeS000G005082E2AtanSeries.hi = N3.frac (448590886914950330113404228453014330309559868992659667544068288807146325748910844523223859396610894281585800810928505526681107771221021404154121740474995447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5c08be0c0990d66
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (448590886897784904885449378221927569584519156205584349037897708994063522854762261024686006302721675146563055708585112600521045026509103424511061840812485897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (448590886897784904885449378221927569584519156205584349037897708994063522854762261024686006302721675146563055708585112600521045026509103424511061840812485897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanH0) - ((q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanP6) / (13 : Rat))) = q11EdgeS000G005082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (448590886914950330113404228453014330309559868992659667544068288807146325748910844523223859396610894281585800810928505526681107771221021404154121740474995447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (448590886914950330113404228453014330309559868992659667544068288807146325748910844523223859396610894281585800810928505526681107771221021404154121740474995447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanH0) + ((q11EdgeS000G005082E2AtanDown * q11EdgeS000G005082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G005082E2AtanUp - q11EdgeS000G005082E2AtanDown)) = q11EdgeS000G005082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3bbfe97e3c15d1e3 : q11EdgeS000G005082E2AtanShifted.lo = N3.frac (448590886897784904885449378221927569584519156205584349037897708994063522854762261024686006302721675146563055708585112600521045026509103424511061840812485897) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G005082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2dc0b62bc798e8c : q11EdgeS000G005082E2AtanShifted.hi = N3.frac (448590886914950330113404228453014330309559868992659667544068288807146325748910844523223859396610894281585800810928505526681107771221021404154121740474995447) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G005082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E2AtanShifted_exact : atanS q11EdgeS000G005082E2AtanReduced = q11EdgeS000G005082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G005082E2AtanReduced q11EdgeS000G005082E2AtanRatio q11EdgeS000G005082E2AtanIndex q11EdgeS000G005082E2AtanSeries q11EdgeS000G005082E2AtanShifted
    q11EdgeS000G005082E2AtanIndex_exact q11EdgeS000G005082E2AtanRatio_exact q11EdgeS000G005082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082E2AtanSeries.lo = N3.frac (448590886897784904885449378221927569584519156205584349037897708994063522854762261024686006302721675146563055708585112600521045026509103424511061840812485897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd8113fffa295a3e
  have hBridge5 : q11EdgeS000G005082E2AtanSeries.hi = N3.frac (448590886914950330113404228453014330309559868992659667544068288807146325748910844523223859396610894281585800810928505526681107771221021404154121740474995447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5c08be0c0990d66
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (448590886897784904885449378221927569584519156205584349037897708994063522854762261024686006302721675146563055708585112600521045026509103424511061840812485897 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (448590886897784904885449378221927569584519156205584349037897708994063522854762261024686006302721675146563055708585112600521045026509103424511061840812485897 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G005082E2AtanSeries.lo) = N3.frac (448590886897784904885449378221927569584519156205584349037897708994063522854762261024686006302721675146563055708585112600521045026509103424511061840812485897) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (448590886914950330113404228453014330309559868992659667544068288807146325748910844523223859396610894281585800810928505526681107771221021404154121740474995447 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (448590886914950330113404228453014330309559868992659667544068288807146325748910844523223859396610894281585800810928505526681107771221021404154121740474995447 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G005082E2AtanSeries.hi) = N3.frac (448590886914950330113404228453014330309559868992659667544068288807146325748910844523223859396610894281585800810928505526681107771221021404154121740474995447) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G005082E2AtanShifted.lo = N3.frac (448590886897784904885449378221927569584519156205584349037897708994063522854762261024686006302721675146563055708585112600521045026509103424511061840812485897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3bbfe97e3c15d1e3
  have hBridge17 : q11EdgeS000G005082E2AtanShifted.hi = N3.frac (448590886914950330113404228453014330309559868992659667544068288807146325748910844523223859396610894281585800810928505526681107771221021404154121740474995447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2dc0b62bc798e8c
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (448590886897784904885449378221927569584519156205584349037897708994063522854762261024686006302721675146563055708585112600521045026509103424511061840812485897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (448590886897784904885449378221927569584519156205584349037897708994063522854762261024686006302721675146563055708585112600521045026509103424511061840812485897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G005082E2AtanSeries.lo) = q11EdgeS000G005082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (448590886914950330113404228453014330309559868992659667544068288807146325748910844523223859396610894281585800810928505526681107771221021404154121740474995447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (448590886914950330113404228453014330309559868992659667544068288807146325748910844523223859396610894281585800810928505526681107771221021404154121740474995447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G005082E2AtanSeries.hi) = q11EdgeS000G005082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G005082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ff40769a8c496f86 : q11EdgeS000G005082E2AtanPositive.lo = N3.frac (556907015333451952748336708359044946566774637848667265444799291407276222831869264046016535828766725838114939431501835924499746094078751768435262801974337254651273675101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G005082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b3f85d984914823 : q11EdgeS000G005082E2AtanPositive.hi = N3.frac (556907015333779357253538482448629355431125470900710776052434669482495360197157130518091190886362556773456613510252225380139233261133662843164296889063351887243585485712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G005082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082E2AtanPositive_exact : atanP q11EdgeS000G005082E2AtanMagnitude = q11EdgeS000G005082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G005082E2AtanMagnitude q11EdgeS000G005082E2AtanReduced q11EdgeS000G005082E2AtanShifted q11EdgeS000G005082E2AtanPositive
    q11EdgeS000G005082E2AtanReduced_exact q11EdgeS000G005082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082E2AtanMagnitude = N3.frac (31747010633044297769) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (1 : Int) * 754711006250000000 < (31747010633044297769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30992299626794297768 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G005082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G005082E2AtanShifted.lo = N3.frac (448590886897784904885449378221927569584519156205584349037897708994063522854762261024686006302721675146563055708585112600521045026509103424511061840812485897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3bbfe97e3c15d1e3
  have hBridge24 : q11EdgeS000G005082E2AtanShifted.hi = N3.frac (448590886914950330113404228453014330309559868992659667544068288807146325748910844523223859396610894281585800810928505526681107771221021404154121740474995447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2dc0b62bc798e8c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (448590886914950330113404228453014330309559868992659667544068288807146325748910844523223859396610894281585800810928505526681107771221021404154121740474995447 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (556907015333451952748336708359044946566774637848667265444799291407276222831869264046016535828766725838114939431501835924499746094078751768435262801974337254651273675101221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082E2AtanShifted.hi) = N3.frac (556907015333451952748336708359044946566774637848667265444799291407276222831869264046016535828766725838114939431501835924499746094078751768435262801974337254651273675101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (448590886897784904885449378221927569584519156205584349037897708994063522854762261024686006302721675146563055708585112600521045026509103424511061840812485897 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (556907015333779357253538482448629355431125470900710776052434669482495360197157130518091190886362556773456613510252225380139233261133662843164296889063351887243585485712347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082E2AtanShifted.lo) = N3.frac (556907015333779357253538482448629355431125470900710776052434669482495360197157130518091190886362556773456613510252225380139233261133662843164296889063351887243585485712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G005082E2AtanPositive.lo = N3.frac (556907015333451952748336708359044946566774637848667265444799291407276222831869264046016535828766725838114939431501835924499746094078751768435262801974337254651273675101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff40769a8c496f86
  have hBridge46 : q11EdgeS000G005082E2AtanPositive.hi = N3.frac (556907015333779357253538482448629355431125470900710776052434669482495360197157130518091190886362556773456613510252225380139233261133662843164296889063351887243585485712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b3f85d984914823
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (556907015333451952748336708359044946566774637848667265444799291407276222831869264046016535828766725838114939431501835924499746094078751768435262801974337254651273675101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (556907015333451952748336708359044946566774637848667265444799291407276222831869264046016535828766725838114939431501835924499746094078751768435262801974337254651273675101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082E2AtanShifted.hi) = q11EdgeS000G005082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (556907015333779357253538482448629355431125470900710776052434669482495360197157130518091190886362556773456613510252225380139233261133662843164296889063351887243585485712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (556907015333779357253538482448629355431125470900710776052434669482495360197157130518091190886362556773456613510252225380139233261133662843164296889063351887243585485712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082E2AtanShifted.lo) = q11EdgeS000G005082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G005082E2AtanValue_exact : atanI q11EdgeS000G005082E2AtanArgument = q11EdgeS000G005082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G005082E2AtanArgument q11EdgeS000G005082E2AtanMagnitude q11EdgeS000G005082E2AtanPositive q11EdgeS000G005082E2AtanValue
    q11EdgeS000G005082E2AtanMagnitude_exact q11EdgeS000G005082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082E2AtanArgument = N3.frac (31747010633044297769) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (0 : Int) * 754711006250000000 ≤ (31747010633044297769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31747010633044297769 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G005082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082E2AtanPositive.lo = N3.frac (556907015333451952748336708359044946566774637848667265444799291407276222831869264046016535828766725838114939431501835924499746094078751768435262801974337254651273675101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff40769a8c496f86
  have hBridge10 : q11EdgeS000G005082E2AtanPositive.hi = N3.frac (556907015333779357253538482448629355431125470900710776052434669482495360197157130518091190886362556773456613510252225380139233261133662843164296889063351887243585485712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b3f85d984914823
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1700975428315 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (556907015333451952748336708359044946566774637848667265444799291407276222831869264046016535828766725838114939431501835924499746094078751768435262801974337254651273675101221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 210780551460204827803063899117216148739273862341147314054885797208259120789778771327165185307348190764737109595163889670295302041774580577842729460132945742201263275114496 rfl
  have hInt13 : (556907015333451952748336708359044946566774637848667265444799291407276222831869264046016535828766725838114939431501835924499746094078751768435262801974337254651273675101221 : Int) * 1099511627776 < ((1700975428315 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 149204506969193879557151261755828782441386882199892367200668059422332546346570265110131937028638998587952564932487339330217860363277683899909183443342254257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G005082E2AtanPositive.lo) = N3.frac (1700975428315) 1099511627776 := root129_rdn_cert (1700975428315 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1700975428317 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (556907015333779357253538482448629355431125470900710776052434669482495360197157130518091190886362556773456613510252225380139233261133662843164296889063351887243585485712347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 210780553486404609004822576037279244152595589178805034568707432991873437186368165060771167800181674467753357431631738740190255386972163323523440646113087210190240871350271 rfl
  have hInt17 : (556907015333779357253538482448629355431125470900710776052434669482495360197157130518091190886362556773456613510252225380139233261133662843164296889063351887243585485712347 : Int) * 1099511627776 ≤ (1700975428317 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 149204504942994098355392584835765687028065155362234646686846423638718229949980871376525954535805514884936317096019490260322907018080101154228472257362112789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G005082E2AtanPositive.hi) = N3.frac (1700975428317) 1099511627776 := root129_rup_cert (1700975428317 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G005082E2AtanValue.lo = N3.frac (1700975428315) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G005082E2AtanValue.hi = N3.frac (1700975428317) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700975428315 : Int) * 1099511627776 = (1700975428315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G005082E2AtanPositive.lo) = q11EdgeS000G005082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700975428317 : Int) * 1099511627776 = (1700975428317 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G005082E2AtanPositive.hi) = q11EdgeS000G005082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G005082E2 : EV := ⟨⟨((-416291251199 : Rat) / 549755813888), ((-832582502391 : Rat) / 1099511627776)⟩, ⟨((-989831874873 : Rat) / 1099511627776), ((-1979663749713 : Rat) / 2199023255552)⟩, ⟨((1700975428315 : Rat) / 1099511627776), ((1700975428317 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G005082E2AtU_exact : edge q11EdgeS000G005082E2U q11EdgeS000G005082Y = q11EdgeS000G005082E2 := by
  refine q11Edge082_exact q11EdgeS000G005082E2U q11EdgeS000G005082Y q11EdgeS000G005082E2LogArgument q11EdgeS000G005082E2AtanArgument q11EdgeS000G005082E2LogValue q11EdgeS000G005082E2AtanValue q11EdgeS000G005082E2
    q11EdgeS000G005082E2LogArgument_exact q11EdgeS000G005082E2AtanArgument_exact q11EdgeS000G005082E2LogValue_exact q11EdgeS000G005082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082E2U = N3.frac (31747010633044297769) (78126390273907405000) := rfl
  have hBridge5 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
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
  have hInt17 : 0 < (78126390273907405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78126390273907404999 rfl
  have hInt18 : (0 : Int) * 78126390273907405000 ≤ (31747010633044297769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31747010633044297769 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G005082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15625278054781481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15625278054781480 rfl
  have hInt22 : (0 : Int) * 15625278054781481 ≤ (150942201250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150942201250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G005082E2LogValue.lo = N3.frac (-989831874873) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G005082E2LogValue.hi = N3.frac (-1979663749713) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-989831874873 : Int) * (1099511627776 : Int) = (-989831874873 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E2LogValue.lo) = N3.frac (-989831874873) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1979663749713 : Int) * (2199023255552 : Int) = (-1979663749713 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E2LogValue.hi) = N3.frac (-1979663749713) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G005082E2AtanValue.lo = N3.frac (1700975428315) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G005082E2AtanValue.hi = N3.frac (1700975428317) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-989831874873 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2089343502649 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2089343502649) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31747010633044297769 : Int) * (-2089343502649 : Int) * (85900874542326985371450081280000 : Int) = (-66330410394679819922658996290081 : Int) * 78126390273907405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E2LogValue.lo) - (1 : Rat))) = N3.frac (-66330410394679819922658996290081) (85900874542326985371450081280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (150942201250000 : Int) * (1700975428315 : Int) * (1073760931779087317143126016 : Int) = (16046810963876729899609375 : Int) * 15625278054781481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G005082Y * q11EdgeS000G005082E2AtanValue.lo) = N3.frac (16046810963876729899609375) (1073760931779087317143126016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-66330410394679819922658996290081 : Int) * 1073760931779087317143126016 + (16046810963876729899609375 : Int) * 85900874542326985371450081280000) * (85900874542326985371450081280000 : Int) = (-65046665517569681530690246290081 : Int) * 85900874542326985371450081280000 * 1073760931779087317143126016 := rfl
  have hBridge57 : ((q11EdgeS000G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082E2AtanValue.lo)) = N3.frac (-65046665517569681530690246290081) (85900874542326985371450081280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1979663749713 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4178687005265 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4178687005265) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34360349816930794148580032512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31747010633044297769 : Int) * (-4178687005265 : Int) * (34360349816930794148580032512000 : Int) = (-26532164157662397698885506150757 : Int) * 78126390273907405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E2LogValue.hi) - (1 : Rat))) = N3.frac (-26532164157662397698885506150757) (34360349816930794148580032512000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (150942201250000 : Int) * (1700975428317 : Int) * (1073760931779087317143126016 : Int) = (16046810963895597674765625 : Int) * 15625278054781481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G005082Y * q11EdgeS000G005082E2AtanValue.hi) = N3.frac (16046810963895597674765625) (1073760931779087317143126016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34360349816930794148580032512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34360349816930794148580032512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-26532164157662397698885506150757 : Int) * 1073760931779087317143126016 + (16046810963895597674765625 : Int) * 34360349816930794148580032512000) * (34360349816930794148580032512000 : Int) = (-26018666206817738573293006150757 : Int) * 34360349816930794148580032512000 * 1073760931779087317143126016 := rfl
  have hBridge77 : ((q11EdgeS000G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082E2AtanValue.hi)) = N3.frac (-26018666206817738573293006150757) (34360349816930794148580032512000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (85900874542326985371450081280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-832582502398 : Int) * 85900874542326985371450081280000 ≤ (-65046665517569681530690246290081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3204383210292218789589516550144 rfl
  have hInt80 : (-65046665517569681530690246290081 : Int) * 1099511627776 < ((-832582502398 : Int)+1) * 85900874542326985371450081280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82696491332034766581860564729855 rfl
  have hBridge81 : (rdn ((q11EdgeS000G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082E2AtanValue.lo))) = N3.frac (-832582502398) 1099511627776 := root129_rdn_cert (-832582502398 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34360349816930794148580032512000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-832582502391 : Int)-1) * 34360349816930794148580032512000 < (-26018666206817738573293006150757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26164473635977448910468644077567 rfl
  have hInt84 : (-26018666206817738573293006150757 : Int) * 1099511627776 ≤ (-832582502391 : Int) * 34360349816930794148580032512000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8195876180953345238111388434432 rfl
  have hBridge85 : (rup ((q11EdgeS000G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082E2AtanValue.hi))) = N3.frac (-832582502391) 1099511627776 := root129_rup_cert (-832582502391 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G005082E2.g.lo = N3.frac (-416291251199) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-832582502398 : Int) * 549755813888 = (-416291251199 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082E2AtanValue.lo))) = q11EdgeS000G005082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G005082E2.g.hi = N3.frac (-832582502391) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-832582502391 : Int) * 1099511627776 = (-832582502391 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082E2AtanValue.hi))) = q11EdgeS000G005082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G005082E2.l.lo = N3.frac (-989831874873) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-989831874873 : Int) * 1099511627776 = (-989831874873 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E2LogValue.lo) = q11EdgeS000G005082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G005082E2.l.hi = N3.frac (-1979663749713) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1979663749713 : Int) * 2199023255552 = (-1979663749713 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082E2LogValue.hi) = q11EdgeS000G005082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G005082E2.a.lo = N3.frac (1700975428315) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1700975428315 : Int) * 1099511627776 = (1700975428315 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G005082E2AtanValue.lo = q11EdgeS000G005082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G005082E2.a.hi = N3.frac (1700975428317) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1700975428317 : Int) * 1099511627776 = (1700975428317 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G005082E2AtanValue.hi = q11EdgeS000G005082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G005082E2_exact : edge (q11EdgeS000G005082X - 2) q11EdgeS000G005082Y = q11EdgeS000G005082E2 := by
  rw [q11EdgeS000G005082E2U_exact]
  exact q11EdgeS000G005082E2AtU_exact

end Li2Lean.P0.Q11Data
end
