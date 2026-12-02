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
def q11EdgeS000G005082F01U : Rat := ((305189376591720215269 : Rat) / 78126390273907405000)
def q11EdgeS000G005082F01LogArgument : Rat := ((93141125173145777766735439945991700742361 : Rat) / 6103732857230893568861166513834025000000)
def q11EdgeS000G005082F01AtanArgument : Rat := ((305189376591720215269 : Rat) / 754711006250000000)
theorem q11EdgeS000G005082F01U_exact : q11EdgeS000G005082X + frequencyEdge 1 = q11EdgeS000G005082F01U := by
  have hBridge1 : q11EdgeS000G005082X = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187999791180859107769 : Int) * 2 + (3 : Int) * 78126390273907405000) * (78126390273907405000 : Int) = (305189376591720215269 : Int) * 78126390273907405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G005082X + frequencyEdge 1) = N3.frac (305189376591720215269) (78126390273907405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G005082F01U = N3.frac (305189376591720215269) (78126390273907405000) := rfl
  have hInt9 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (305189376591720215269 : Int) * 78126390273907405000 = (305189376591720215269 : Int) * 78126390273907405000 := rfl
  have hBridge12 : (q11EdgeS000G005082X + frequencyEdge 1) = q11EdgeS000G005082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G005082F01LogArgument_exact : q11EdgeS000G005082F01U ^ 2 + q11EdgeS000G005082Y ^ 2 = q11EdgeS000G005082F01LogArgument := by
  have hBridge1 : q11EdgeS000G005082F01U = N3.frac (305189376591720215269) (78126390273907405000) := rfl
  have hInt2 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (305189376591720215269 : Int) * (305189376591720215269 : Int) * (6103732857230893568861166513834025000000 : Int) = (93140555584442822879196377445991700742361 : Int) * 78126390273907405000 * 78126390273907405000 := rfl
  have hBridge6 : (q11EdgeS000G005082F01U * q11EdgeS000G005082F01U) = N3.frac (93140555584442822879196377445991700742361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F01U ^ 2) = (q11EdgeS000G005082F01U * q11EdgeS000G005082F01U) := pow_two q11EdgeS000G005082F01U
  have hBridge8 : (q11EdgeS000G005082F01U ^ 2) = N3.frac (93140555584442822879196377445991700742361) (6103732857230893568861166513834025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((93140555584442822879196377445991700742361 : Int) * 244149314289235742754446660553361 + (22783548118195501562500000000 : Int) * 6103732857230893568861166513834025000000) * (6103732857230893568861166513834025000000 : Int) = (93141125173145777766735439945991700742361 : Int) * 6103732857230893568861166513834025000000 * 244149314289235742754446660553361 := rfl
  have hBridge21 : ((q11EdgeS000G005082F01U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = N3.frac (93141125173145777766735439945991700742361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G005082F01LogArgument = N3.frac (93141125173145777766735439945991700742361) (6103732857230893568861166513834025000000) := rfl
  have hInt23 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93141125173145777766735439945991700742361 : Int) * 6103732857230893568861166513834025000000 = (93141125173145777766735439945991700742361 : Int) * 6103732857230893568861166513834025000000 := rfl
  have hBridge26 : ((q11EdgeS000G005082F01U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = q11EdgeS000G005082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G005082F01AtanArgument_exact : q11EdgeS000G005082F01U / q11EdgeS000G005082Y = q11EdgeS000G005082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G005082F01U = N3.frac (305189376591720215269) (78126390273907405000) := rfl
  have hBridge2 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (150942201250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (305189376591720215269 : Int) * 15625278054781481 * (754711006250000000 : Int) = (305189376591720215269 : Int) * 78126390273907405000 * (150942201250000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G005082F01U / q11EdgeS000G005082Y) = N3.frac (305189376591720215269) (754711006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G005082F01AtanArgument = N3.frac (305189376591720215269) (754711006250000000) := rfl
  have hInt10 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305189376591720215269 : Int) * 754711006250000000 = (305189376591720215269 : Int) * 754711006250000000 := rfl
  have hBridge13 : (q11EdgeS000G005082F01U / q11EdgeS000G005082Y) = q11EdgeS000G005082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G005082F01LogK : Int := 4
def q11EdgeS000G005082F01LogDown : Rat := ((524319259559 : Rat) / 549755813888)
def q11EdgeS000G005082F01LogUp : Rat := ((1048638519119 : Rat) / 1099511627776)
def q11EdgeS000G005082F01LogY : Rat := ((-25436554329 : Rat) / 1074075073447)
theorem q11EdgeS000G005082F01LogK_exact : logRed q11EdgeS000G005082F01LogArgument = q11EdgeS000G005082F01LogK := by
  have hBridge1 : q11EdgeS000G005082F01LogArgument = N3.frac (93141125173145777766735439945991700742361) (6103732857230893568861166513834025000000) := rfl
  have hInt2 : (6103732857230893568861166513834025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1101129014229645037256924248178078931241 : Int) * 93141125173145777766735439945991700742361 + (-16802897136077314699576056335252095932607 : Int) * 6103732857230893568861166513834025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G005082F01LogArgument.num = (93141125173145777766735439945991700742361 : Int) ∧ q11EdgeS000G005082F01LogArgument.den = (6103732857230893568861166513834025000000 : Nat) := N3.canonical hInt2 (1101129014229645037256924248178078931241) (-16802897136077314699576056335252095932607) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 93141125173145777766735439945991700742361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (93141125173145777766735439945991700742361 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 93141125173145777766735439945991700742361 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6103732857230893568861166513834025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6103732857230893568861166513834025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6103732857230893568861166513834025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97659725715694297101778664221344400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93141125173145777766735439945991700742361 : Int) * 1 * (97659725715694297101778664221344400000000 : Int) = (93141125173145777766735439945991700742361 : Int) * 6103732857230893568861166513834025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G005082F01LogArgument / pow2z (4 : Int)) = N3.frac (93141125173145777766735439945991700742361) (97659725715694297101778664221344400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (97659725715694297101778664221344400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97659725715694297101778664221344399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (93141125173145777766735439945991700742361 : Int) * 3 ≤ (4 : Int) * 97659725715694297101778664221344400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111215527343339855106908337047402497772917 rfl
  have hBridge42 : (q11EdgeS000G005082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (97659725715694297101778664221344400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97659725715694297101778664221344399999999 rfl
  have hInt45 : (2 : Int) * 97659725715694297101778664221344400000000 ≤ (93141125173145777766735439945991700742361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84103924088048739096648991395286302227083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G005082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G005082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G005082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 93141125173145777766735439945991700742361 : Int) - (Nat.log2 6103732857230893568861166513834025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G005082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G005082F01LogDown_exact : rdn (q11EdgeS000G005082F01LogArgument / pow2z q11EdgeS000G005082F01LogK) = q11EdgeS000G005082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G005082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G005082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F01LogArgument = N3.frac (93141125173145777766735439945991700742361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97659725715694297101778664221344400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93141125173145777766735439945991700742361 : Int) * 1 * (97659725715694297101778664221344400000000 : Int) = (93141125173145777766735439945991700742361 : Int) * 6103732857230893568861166513834025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F01LogArgument / pow2z q11EdgeS000G005082F01LogK) = N3.frac (93141125173145777766735439945991700742361) (97659725715694297101778664221344400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97659725715694297101778664221344400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048638519118 : Int) * 97659725715694297101778664221344400000000 ≤ (93141125173145777766735439945991700742361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37953550837735827686066226757771507419136 rfl
  have hInt18 : (93141125173145777766735439945991700742361 : Int) * 1099511627776 < ((1048638519118 : Int)+1) * 97659725715694297101778664221344400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59706174877958469415712437463572892580863 rfl
  have hBridge19 : (rdn (q11EdgeS000G005082F01LogArgument / pow2z q11EdgeS000G005082F01LogK)) = N3.frac (1048638519118) 1099511627776 := root129_rdn_cert (1048638519118 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082F01LogDown = N3.frac (524319259559) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048638519118 : Int) * 549755813888 = (524319259559 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G005082F01LogArgument / pow2z q11EdgeS000G005082F01LogK)) = q11EdgeS000G005082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082F01LogUp_exact : rup (q11EdgeS000G005082F01LogArgument / pow2z q11EdgeS000G005082F01LogK) = q11EdgeS000G005082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G005082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G005082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F01LogArgument = N3.frac (93141125173145777766735439945991700742361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97659725715694297101778664221344400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93141125173145777766735439945991700742361 : Int) * 1 * (97659725715694297101778664221344400000000 : Int) = (93141125173145777766735439945991700742361 : Int) * 6103732857230893568861166513834025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F01LogArgument / pow2z q11EdgeS000G005082F01LogK) = N3.frac (93141125173145777766735439945991700742361) (97659725715694297101778664221344400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97659725715694297101778664221344400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048638519119 : Int)-1) * 97659725715694297101778664221344400000000 < (93141125173145777766735439945991700742361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37953550837735827686066226757771507419135 rfl
  have hInt18 : (93141125173145777766735439945991700742361 : Int) * 1099511627776 ≤ (1048638519119 : Int) * 97659725715694297101778664221344400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59706174877958469415712437463572892580864 rfl
  have hBridge19 : (rup (q11EdgeS000G005082F01LogArgument / pow2z q11EdgeS000G005082F01LogK)) = N3.frac (1048638519119) 1099511627776 := root129_rup_cert (1048638519119 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082F01LogUp = N3.frac (1048638519119) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048638519119 : Int) * 1099511627776 = (1048638519119 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G005082F01LogArgument / pow2z q11EdgeS000G005082F01LogK)) = q11EdgeS000G005082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082F01LogY_exact : logCoordinate q11EdgeS000G005082F01LogDown = q11EdgeS000G005082F01LogY := by
  have hBridge1 : q11EdgeS000G005082F01LogDown = N3.frac (524319259559) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((524319259559 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-25436554329 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G005082F01LogDown - (1 : Rat)) = N3.frac (-25436554329) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((524319259559 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1074075073447 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G005082F01LogDown + (1 : Rat)) = N3.frac (1074075073447) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25436554329 : Int) * 549755813888 * (1074075073447 : Int) = (-25436554329 : Int) * 549755813888 * (1074075073447 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G005082F01LogDown - (1 : Rat)) / (q11EdgeS000G005082F01LogDown + (1 : Rat))) = N3.frac (-25436554329) (1074075073447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G005082F01LogDown = ((q11EdgeS000G005082F01LogDown - (1 : Rat)) / (q11EdgeS000G005082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G005082F01LogDown = N3.frac (-25436554329) (1074075073447) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G005082F01LogY = N3.frac (-25436554329) (1074075073447) := rfl
  have hInt23 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25436554329 : Int) * 1074075073447 = (-25436554329 : Int) * 1074075073447 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G005082F01LogDown = q11EdgeS000G005082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G005082F01LogH0 : Rat := ((786843422950991384746239126299538573950010161208208364572005508875453999116415405887224861743665931476168485107251589503308 : Rat) / 786696300375932882203427645449945124520149935336078536426825486854777193945280056492635650750612143016351844803724368098865)
def q11EdgeS000G005082F01LogH1 : Rat := ((682156482767139453001691590866373562553824486434606940069951148021428273102124288894934768536348769 : Rat) / 2045780745822806600896865040534248436120320595632573269699239040470916832312480324440470178209941955)
def q11EdgeS000G005082F01LogH2 : Rat := ((118269449381841230627457397249967478207945297742933127815061795157094503008 : Rat) / 591110340233279419048877628125894254890007603380651221857138769026743779665)
def q11EdgeS000G005082F01LogH3 : Rat := ((14646057296552266365273286514359149262436563433815 : Rat) / 102477678033919857893930896420184350573381785541037)
def q11EdgeS000G005082F01LogH4 : Rat := ((12695833062067152406842068 : Rat) / 114210089076617666001719091)
def q11EdgeS000G005082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082F01LogP1 : Rat := ((647018296132168640241 : Rat) / 1153637263400178444461809)
def q11EdgeS000G005082F01LogP2 : Rat := ((418632675529774672804206248135154884538081 : Rat) / 1330878935505452699921180472989407150303659552481)
def q11EdgeS000G005082F01LogP3 : Rat := ((270863000426525817546957141114613713331245578809303521153517521 : Rat) / 1535351533073453036490591241885439623090928839949743433395165633835698129)
def q11EdgeS000G005082F01LogP4 : Rat := ((175253317021217602127210429761871089006038247583691775773617511074678006564739162561 : Rat) / 1771238740972126927183432935527487823480797052495734432640033801273521066937212402112961193255361)
def q11EdgeS000G005082F01LogP5 : Rat := ((113392102570579001381972898517281469388450939924284329571835129622152984836561297379255262708528425217201 : Rat) / 2043367013963462031697214663506350972779610221652152042667079186635784919338389757123728962988602968873641155334349008049)
def q11EdgeS000G005082F01LogP6 : Rat := ((73366765000060125218367177261555400723034266078346842498202214495638302913461669246602804123567411305026257584550511253985441 : Rat) / 2357304330111002553364063755180055199926871161257647230377940783611665133806950906076040953502054436439126449770514138141042763984792676814100641)
theorem q11EdgeS000G005082F01LogH6_exact : hsum (q11EdgeS000G005082F01LogY ^ 2) 6 0 = q11EdgeS000G005082F01LogH6 := by
  have hBridge1 : q11EdgeS000G005082F01LogY = N3.frac (-25436554329) (1074075073447) := rfl
  have hInt2 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25436554329 : Int) * (-25436554329 : Int) * (1153637263400178444461809 : Int) = (647018296132168640241 : Int) * 1074075073447 * 1074075073447 := rfl
  have hBridge6 : (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) = N3.frac (647018296132168640241) (1153637263400178444461809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F01LogY ^ 2) = (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) := pow_two q11EdgeS000G005082F01LogY
  have hBridge8 : (q11EdgeS000G005082F01LogY ^ 2) = N3.frac (647018296132168640241) (1153637263400178444461809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G005082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G005082F01LogH5_exact : hsum (q11EdgeS000G005082F01LogY ^ 2) 5 1 = q11EdgeS000G005082F01LogH5 := by
  have hBridge1 : q11EdgeS000G005082F01LogY = N3.frac (-25436554329) (1074075073447) := rfl
  have hInt2 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25436554329 : Int) * (-25436554329 : Int) * (1153637263400178444461809 : Int) = (647018296132168640241 : Int) * 1074075073447 * 1074075073447 := rfl
  have hBridge6 : (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) = N3.frac (647018296132168640241) (1153637263400178444461809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F01LogY ^ 2) = (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) := pow_two q11EdgeS000G005082F01LogY
  have hBridge8 : (q11EdgeS000G005082F01LogY ^ 2) = N3.frac (647018296132168640241) (1153637263400178444461809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (647018296132168640241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1153637263400178444461809 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G005082F01LogY ^ 2) * q11EdgeS000G005082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082F01LogY ^ 2) * q11EdgeS000G005082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082F01LogY ^ 2) * q11EdgeS000G005082F01LogH6)) = q11EdgeS000G005082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F01LogY ^ 2) 5 0 q11EdgeS000G005082F01LogH6 q11EdgeS000G005082F01LogH5 q11EdgeS000G005082F01LogH6_exact hBridge32
theorem q11EdgeS000G005082F01LogH4_exact : hsum (q11EdgeS000G005082F01LogY ^ 2) 4 2 = q11EdgeS000G005082F01LogH4 := by
  have hBridge1 : q11EdgeS000G005082F01LogY = N3.frac (-25436554329) (1074075073447) := rfl
  have hInt2 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25436554329 : Int) * (-25436554329 : Int) * (1153637263400178444461809 : Int) = (647018296132168640241 : Int) * 1074075073447 * 1074075073447 := rfl
  have hBridge6 : (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) = N3.frac (647018296132168640241) (1153637263400178444461809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F01LogY ^ 2) = (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) := pow_two q11EdgeS000G005082F01LogY
  have hBridge8 : (q11EdgeS000G005082F01LogY ^ 2) = N3.frac (647018296132168640241) (1153637263400178444461809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F01LogH4 = N3.frac (12695833062067152406842068) (114210089076617666001719091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12690009897401962889079899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (647018296132168640241 : Int) * (1 : Int) * (12690009897401962889079899 : Int) = (647018296132168640241 : Int) * 1153637263400178444461809 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G005082F01LogY ^ 2) * q11EdgeS000G005082F01LogH5) = N3.frac (647018296132168640241) (12690009897401962889079899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12690009897401962889079899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114210089076617666001719091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12690009897401962889079899 + (647018296132168640241 : Int) * 9) * (114210089076617666001719091 : Int) = (12695833062067152406842068 : Int) * 9 * 12690009897401962889079899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082F01LogY ^ 2) * q11EdgeS000G005082F01LogH5)) = N3.frac (12695833062067152406842068) (114210089076617666001719091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114210089076617666001719091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114210089076617666001719091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12695833062067152406842068 : Int) * 114210089076617666001719091 = (12695833062067152406842068 : Int) * 114210089076617666001719091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082F01LogY ^ 2) * q11EdgeS000G005082F01LogH5)) = q11EdgeS000G005082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F01LogY ^ 2) 4 1 q11EdgeS000G005082F01LogH5 q11EdgeS000G005082F01LogH4 q11EdgeS000G005082F01LogH5_exact hBridge32
theorem q11EdgeS000G005082F01LogH3_exact : hsum (q11EdgeS000G005082F01LogY ^ 2) 3 3 = q11EdgeS000G005082F01LogH3 := by
  have hBridge1 : q11EdgeS000G005082F01LogY = N3.frac (-25436554329) (1074075073447) := rfl
  have hInt2 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25436554329 : Int) * (-25436554329 : Int) * (1153637263400178444461809 : Int) = (647018296132168640241 : Int) * 1074075073447 * 1074075073447 := rfl
  have hBridge6 : (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) = N3.frac (647018296132168640241) (1153637263400178444461809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F01LogY ^ 2) = (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) := pow_two q11EdgeS000G005082F01LogY
  have hBridge8 : (q11EdgeS000G005082F01LogY ^ 2) = N3.frac (647018296132168640241) (1153637263400178444461809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F01LogH3 = N3.frac (14646057296552266365273286514359149262436563433815) (102477678033919857893930896420184350573381785541037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F01LogH4 = N3.frac (12695833062067152406842068) (114210089076617666001719091) := rfl
  have hInt19 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114210089076617666001719091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14639668290559979699132985202883478653340255077291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (647018296132168640241 : Int) * (12695833062067152406842068 : Int) * (14639668290559979699132985202883478653340255077291 : Int) = (912715141755238020043044496524372728044050932 : Int) * 1153637263400178444461809 * 114210089076617666001719091 := rfl
  have hBridge23 : ((q11EdgeS000G005082F01LogY ^ 2) * q11EdgeS000G005082F01LogH4) = N3.frac (912715141755238020043044496524372728044050932) (14639668290559979699132985202883478653340255077291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14639668290559979699132985202883478653340255077291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102477678033919857893930896420184350573381785541037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14639668290559979699132985202883478653340255077291 + (912715141755238020043044496524372728044050932 : Int) * 7) * (102477678033919857893930896420184350573381785541037 : Int) = (14646057296552266365273286514359149262436563433815 : Int) * 7 * 14639668290559979699132985202883478653340255077291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082F01LogY ^ 2) * q11EdgeS000G005082F01LogH4)) = N3.frac (14646057296552266365273286514359149262436563433815) (102477678033919857893930896420184350573381785541037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102477678033919857893930896420184350573381785541037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102477678033919857893930896420184350573381785541037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14646057296552266365273286514359149262436563433815 : Int) * 102477678033919857893930896420184350573381785541037 = (14646057296552266365273286514359149262436563433815 : Int) * 102477678033919857893930896420184350573381785541037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082F01LogY ^ 2) * q11EdgeS000G005082F01LogH4)) = q11EdgeS000G005082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F01LogY ^ 2) 3 2 q11EdgeS000G005082F01LogH4 q11EdgeS000G005082F01LogH3 q11EdgeS000G005082F01LogH4_exact hBridge32
theorem q11EdgeS000G005082F01LogH2_exact : hsum (q11EdgeS000G005082F01LogY ^ 2) 2 4 = q11EdgeS000G005082F01LogH2 := by
  have hBridge1 : q11EdgeS000G005082F01LogY = N3.frac (-25436554329) (1074075073447) := rfl
  have hInt2 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25436554329 : Int) * (-25436554329 : Int) * (1153637263400178444461809 : Int) = (647018296132168640241 : Int) * 1074075073447 * 1074075073447 := rfl
  have hBridge6 : (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) = N3.frac (647018296132168640241) (1153637263400178444461809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F01LogY ^ 2) = (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) := pow_two q11EdgeS000G005082F01LogY
  have hBridge8 : (q11EdgeS000G005082F01LogY ^ 2) = N3.frac (647018296132168640241) (1153637263400178444461809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F01LogH2 = N3.frac (118269449381841230627457397249967478207945297742933127815061795157094503008) (591110340233279419048877628125894254890007603380651221857138769026743779665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F01LogH3 = N3.frac (14646057296552266365273286514359149262436563433815) (102477678033919857893930896420184350573381785541037) := rfl
  have hInt19 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102477678033919857893930896420184350573381785541037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118222068046655883809775525625178850978001520676130244371427753805348755933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (647018296132168640241 : Int) * (14646057296552266365273286514359149262436563433815 : Int) * (118222068046655883809775525625178850978001520676130244371427753805348755933 : Int) = (9476267037069363536374324957725445988755413360576688726808270349149415 : Int) * 1153637263400178444461809 * 102477678033919857893930896420184350573381785541037 := rfl
  have hBridge23 : ((q11EdgeS000G005082F01LogY ^ 2) * q11EdgeS000G005082F01LogH3) = N3.frac (9476267037069363536374324957725445988755413360576688726808270349149415) (118222068046655883809775525625178850978001520676130244371427753805348755933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118222068046655883809775525625178850978001520676130244371427753805348755933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (591110340233279419048877628125894254890007603380651221857138769026743779665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118222068046655883809775525625178850978001520676130244371427753805348755933 + (9476267037069363536374324957725445988755413360576688726808270349149415 : Int) * 5) * (591110340233279419048877628125894254890007603380651221857138769026743779665 : Int) = (118269449381841230627457397249967478207945297742933127815061795157094503008 : Int) * 5 * 118222068046655883809775525625178850978001520676130244371427753805348755933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082F01LogY ^ 2) * q11EdgeS000G005082F01LogH3)) = N3.frac (118269449381841230627457397249967478207945297742933127815061795157094503008) (591110340233279419048877628125894254890007603380651221857138769026743779665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (591110340233279419048877628125894254890007603380651221857138769026743779665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (591110340233279419048877628125894254890007603380651221857138769026743779665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118269449381841230627457397249967478207945297742933127815061795157094503008 : Int) * 591110340233279419048877628125894254890007603380651221857138769026743779665 = (118269449381841230627457397249967478207945297742933127815061795157094503008 : Int) * 591110340233279419048877628125894254890007603380651221857138769026743779665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082F01LogY ^ 2) * q11EdgeS000G005082F01LogH3)) = q11EdgeS000G005082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F01LogY ^ 2) 2 3 q11EdgeS000G005082F01LogH3 q11EdgeS000G005082F01LogH2 q11EdgeS000G005082F01LogH3_exact hBridge32
theorem q11EdgeS000G005082F01LogH1_exact : hsum (q11EdgeS000G005082F01LogY ^ 2) 1 5 = q11EdgeS000G005082F01LogH1 := by
  have hBridge1 : q11EdgeS000G005082F01LogY = N3.frac (-25436554329) (1074075073447) := rfl
  have hInt2 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25436554329 : Int) * (-25436554329 : Int) * (1153637263400178444461809 : Int) = (647018296132168640241 : Int) * 1074075073447 * 1074075073447 := rfl
  have hBridge6 : (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) = N3.frac (647018296132168640241) (1153637263400178444461809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F01LogY ^ 2) = (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) := pow_two q11EdgeS000G005082F01LogY
  have hBridge8 : (q11EdgeS000G005082F01LogY ^ 2) = N3.frac (647018296132168640241) (1153637263400178444461809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F01LogH1 = N3.frac (682156482767139453001691590866373562553824486434606940069951148021428273102124288894934768536348769) (2045780745822806600896865040534248436120320595632573269699239040470916832312480324440470178209941955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F01LogH2 = N3.frac (118269449381841230627457397249967478207945297742933127815061795157094503008) (591110340233279419048877628125894254890007603380651221857138769026743779665) := rfl
  have hInt19 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (591110340233279419048877628125894254890007603380651221857138769026743779665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (681926915274268866965621680178082812040106865210857756566413013490305610770826774813490059403313985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (647018296132168640241 : Int) * (118269449381841230627457397249967478207945297742933127815061795157094503008 : Int) * (681926915274268866965621680178082812040106865210857756566413013490305610770826774813490059403313985 : Int) = (76522497623528678689970229430250171239207074583061167846044843707554110432504693814903044344928 : Int) * 1153637263400178444461809 * 591110340233279419048877628125894254890007603380651221857138769026743779665 := rfl
  have hBridge23 : ((q11EdgeS000G005082F01LogY ^ 2) * q11EdgeS000G005082F01LogH2) = N3.frac (76522497623528678689970229430250171239207074583061167846044843707554110432504693814903044344928) (681926915274268866965621680178082812040106865210857756566413013490305610770826774813490059403313985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (681926915274268866965621680178082812040106865210857756566413013490305610770826774813490059403313985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2045780745822806600896865040534248436120320595632573269699239040470916832312480324440470178209941955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 681926915274268866965621680178082812040106865210857756566413013490305610770826774813490059403313985 + (76522497623528678689970229430250171239207074583061167846044843707554110432504693814903044344928 : Int) * 3) * (2045780745822806600896865040534248436120320595632573269699239040470916832312480324440470178209941955 : Int) = (682156482767139453001691590866373562553824486434606940069951148021428273102124288894934768536348769 : Int) * 3 * 681926915274268866965621680178082812040106865210857756566413013490305610770826774813490059403313985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082F01LogY ^ 2) * q11EdgeS000G005082F01LogH2)) = N3.frac (682156482767139453001691590866373562553824486434606940069951148021428273102124288894934768536348769) (2045780745822806600896865040534248436120320595632573269699239040470916832312480324440470178209941955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2045780745822806600896865040534248436120320595632573269699239040470916832312480324440470178209941955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2045780745822806600896865040534248436120320595632573269699239040470916832312480324440470178209941955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (682156482767139453001691590866373562553824486434606940069951148021428273102124288894934768536348769 : Int) * 2045780745822806600896865040534248436120320595632573269699239040470916832312480324440470178209941955 = (682156482767139453001691590866373562553824486434606940069951148021428273102124288894934768536348769 : Int) * 2045780745822806600896865040534248436120320595632573269699239040470916832312480324440470178209941955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082F01LogY ^ 2) * q11EdgeS000G005082F01LogH2)) = q11EdgeS000G005082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F01LogY ^ 2) 1 4 q11EdgeS000G005082F01LogH2 q11EdgeS000G005082F01LogH1 q11EdgeS000G005082F01LogH2_exact hBridge32
theorem q11EdgeS000G005082F01LogH0_exact : hsum (q11EdgeS000G005082F01LogY ^ 2) 0 6 = q11EdgeS000G005082F01LogH0 := by
  have hBridge1 : q11EdgeS000G005082F01LogY = N3.frac (-25436554329) (1074075073447) := rfl
  have hInt2 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25436554329 : Int) * (-25436554329 : Int) * (1153637263400178444461809 : Int) = (647018296132168640241 : Int) * 1074075073447 * 1074075073447 := rfl
  have hBridge6 : (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) = N3.frac (647018296132168640241) (1153637263400178444461809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F01LogY ^ 2) = (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) := pow_two q11EdgeS000G005082F01LogY
  have hBridge8 : (q11EdgeS000G005082F01LogY ^ 2) = N3.frac (647018296132168640241) (1153637263400178444461809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F01LogH0 = N3.frac (786843422950991384746239126299538573950010161208208364572005508875453999116415405887224861743665931476168485107251589503308) (786696300375932882203427645449945124520149935336078536426825486854777193945280056492635650750612143016351844803724368098865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F01LogH1 = N3.frac (682156482767139453001691590866373562553824486434606940069951148021428273102124288894934768536348769) (2045780745822806600896865040534248436120320595632573269699239040470916832312480324440470178209941955) := rfl
  have hInt19 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2045780745822806600896865040534248436120320595632573269699239040470916832312480324440470178209941955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (786696300375932882203427645449945124520149935336078536426825486854777193945280056492635650750612143016351844803724368098865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (647018296132168640241 : Int) * (682156482767139453001691590866373562553824486434606940069951148021428273102124288894934768536348769 : Int) * (786696300375932882203427645449945124520149935336078536426825486854777193945280056492635650750612143016351844803724368098865 : Int) = (147122575058502542811480849593449429860225872129828145180022020676805171135349394589210993053788459816640303527221404443 : Int) * 1153637263400178444461809 * 2045780745822806600896865040534248436120320595632573269699239040470916832312480324440470178209941955 := rfl
  have hBridge23 : ((q11EdgeS000G005082F01LogY ^ 2) * q11EdgeS000G005082F01LogH1) = N3.frac (147122575058502542811480849593449429860225872129828145180022020676805171135349394589210993053788459816640303527221404443) (786696300375932882203427645449945124520149935336078536426825486854777193945280056492635650750612143016351844803724368098865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (786696300375932882203427645449945124520149935336078536426825486854777193945280056492635650750612143016351844803724368098865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (786696300375932882203427645449945124520149935336078536426825486854777193945280056492635650750612143016351844803724368098865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 786696300375932882203427645449945124520149935336078536426825486854777193945280056492635650750612143016351844803724368098865 + (147122575058502542811480849593449429860225872129828145180022020676805171135349394589210993053788459816640303527221404443 : Int) * 1) * (786696300375932882203427645449945124520149935336078536426825486854777193945280056492635650750612143016351844803724368098865 : Int) = (786843422950991384746239126299538573950010161208208364572005508875453999116415405887224861743665931476168485107251589503308 : Int) * 1 * 786696300375932882203427645449945124520149935336078536426825486854777193945280056492635650750612143016351844803724368098865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082F01LogY ^ 2) * q11EdgeS000G005082F01LogH1)) = N3.frac (786843422950991384746239126299538573950010161208208364572005508875453999116415405887224861743665931476168485107251589503308) (786696300375932882203427645449945124520149935336078536426825486854777193945280056492635650750612143016351844803724368098865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (786696300375932882203427645449945124520149935336078536426825486854777193945280056492635650750612143016351844803724368098865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (786696300375932882203427645449945124520149935336078536426825486854777193945280056492635650750612143016351844803724368098865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (786843422950991384746239126299538573950010161208208364572005508875453999116415405887224861743665931476168485107251589503308 : Int) * 786696300375932882203427645449945124520149935336078536426825486854777193945280056492635650750612143016351844803724368098865 = (786843422950991384746239126299538573950010161208208364572005508875453999116415405887224861743665931476168485107251589503308 : Int) * 786696300375932882203427645449945124520149935336078536426825486854777193945280056492635650750612143016351844803724368098865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082F01LogY ^ 2) * q11EdgeS000G005082F01LogH1)) = q11EdgeS000G005082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F01LogY ^ 2) 0 5 q11EdgeS000G005082F01LogH1 q11EdgeS000G005082F01LogH0 q11EdgeS000G005082F01LogH1_exact hBridge32
theorem q11EdgeS000G005082F01LogP0_exact : (q11EdgeS000G005082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G005082F01LogP0 := by
  have hBridge1 : q11EdgeS000G005082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G005082F01LogP1_exact : (q11EdgeS000G005082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G005082F01LogP1 := by
  have hBridge1 : q11EdgeS000G005082F01LogP1 = N3.frac (647018296132168640241) (1153637263400178444461809) := rfl
  have hBridge2 : q11EdgeS000G005082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082F01LogY = N3.frac (-25436554329) (1074075073447) := rfl
  have hInt4 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25436554329 : Int) * (-25436554329 : Int) * (1153637263400178444461809 : Int) = (647018296132168640241 : Int) * 1074075073447 * 1074075073447 := rfl
  have hBridge8 : (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) = N3.frac (647018296132168640241) (1153637263400178444461809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F01LogY ^ 2) = (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) := pow_two q11EdgeS000G005082F01LogY
  have hBridge10 : (q11EdgeS000G005082F01LogY ^ 2) = N3.frac (647018296132168640241) (1153637263400178444461809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (647018296132168640241 : Int) * (1153637263400178444461809 : Int) = (647018296132168640241 : Int) * 1 * 1153637263400178444461809 := rfl
  have hBridge15 : (q11EdgeS000G005082F01LogP0 * (q11EdgeS000G005082F01LogY ^ 2)) = N3.frac (647018296132168640241) (1153637263400178444461809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (647018296132168640241 : Int) * 1153637263400178444461809 = (647018296132168640241 : Int) * 1153637263400178444461809 := rfl
  have hBridge19 : (q11EdgeS000G005082F01LogP0 * (q11EdgeS000G005082F01LogY ^ 2)) = q11EdgeS000G005082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F01LogY ^ 2) 0 q11EdgeS000G005082F01LogP0 q11EdgeS000G005082F01LogP1 q11EdgeS000G005082F01LogP0_exact hBridge19
theorem q11EdgeS000G005082F01LogP2_exact : (q11EdgeS000G005082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G005082F01LogP2 := by
  have hBridge1 : q11EdgeS000G005082F01LogP2 = N3.frac (418632675529774672804206248135154884538081) (1330878935505452699921180472989407150303659552481) := rfl
  have hBridge2 : q11EdgeS000G005082F01LogP1 = N3.frac (647018296132168640241) (1153637263400178444461809) := rfl
  have hBridge3 : q11EdgeS000G005082F01LogY = N3.frac (-25436554329) (1074075073447) := rfl
  have hInt4 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25436554329 : Int) * (-25436554329 : Int) * (1153637263400178444461809 : Int) = (647018296132168640241 : Int) * 1074075073447 * 1074075073447 := rfl
  have hBridge8 : (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) = N3.frac (647018296132168640241) (1153637263400178444461809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F01LogY ^ 2) = (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) := pow_two q11EdgeS000G005082F01LogY
  have hBridge10 : (q11EdgeS000G005082F01LogY ^ 2) = N3.frac (647018296132168640241) (1153637263400178444461809) := hBridge9.trans hBridge8
  have hInt11 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1330878935505452699921180472989407150303659552481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (647018296132168640241 : Int) * (647018296132168640241 : Int) * (1330878935505452699921180472989407150303659552481 : Int) = (418632675529774672804206248135154884538081 : Int) * 1153637263400178444461809 * 1153637263400178444461809 := rfl
  have hBridge15 : (q11EdgeS000G005082F01LogP1 * (q11EdgeS000G005082F01LogY ^ 2)) = N3.frac (418632675529774672804206248135154884538081) (1330878935505452699921180472989407150303659552481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1330878935505452699921180472989407150303659552481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1330878935505452699921180472989407150303659552481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (418632675529774672804206248135154884538081 : Int) * 1330878935505452699921180472989407150303659552481 = (418632675529774672804206248135154884538081 : Int) * 1330878935505452699921180472989407150303659552481 := rfl
  have hBridge19 : (q11EdgeS000G005082F01LogP1 * (q11EdgeS000G005082F01LogY ^ 2)) = q11EdgeS000G005082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F01LogY ^ 2) 1 q11EdgeS000G005082F01LogP1 q11EdgeS000G005082F01LogP2 q11EdgeS000G005082F01LogP1_exact hBridge19
theorem q11EdgeS000G005082F01LogP3_exact : (q11EdgeS000G005082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G005082F01LogP3 := by
  have hBridge1 : q11EdgeS000G005082F01LogP3 = N3.frac (270863000426525817546957141114613713331245578809303521153517521) (1535351533073453036490591241885439623090928839949743433395165633835698129) := rfl
  have hBridge2 : q11EdgeS000G005082F01LogP2 = N3.frac (418632675529774672804206248135154884538081) (1330878935505452699921180472989407150303659552481) := rfl
  have hBridge3 : q11EdgeS000G005082F01LogY = N3.frac (-25436554329) (1074075073447) := rfl
  have hInt4 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25436554329 : Int) * (-25436554329 : Int) * (1153637263400178444461809 : Int) = (647018296132168640241 : Int) * 1074075073447 * 1074075073447 := rfl
  have hBridge8 : (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) = N3.frac (647018296132168640241) (1153637263400178444461809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F01LogY ^ 2) = (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) := pow_two q11EdgeS000G005082F01LogY
  have hBridge10 : (q11EdgeS000G005082F01LogY ^ 2) = N3.frac (647018296132168640241) (1153637263400178444461809) := hBridge9.trans hBridge8
  have hInt11 : (1330878935505452699921180472989407150303659552481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1535351533073453036490591241885439623090928839949743433395165633835698129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (418632675529774672804206248135154884538081 : Int) * (647018296132168640241 : Int) * (1535351533073453036490591241885439623090928839949743433395165633835698129 : Int) = (270863000426525817546957141114613713331245578809303521153517521 : Int) * 1330878935505452699921180472989407150303659552481 * 1153637263400178444461809 := rfl
  have hBridge15 : (q11EdgeS000G005082F01LogP2 * (q11EdgeS000G005082F01LogY ^ 2)) = N3.frac (270863000426525817546957141114613713331245578809303521153517521) (1535351533073453036490591241885439623090928839949743433395165633835698129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1535351533073453036490591241885439623090928839949743433395165633835698129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1535351533073453036490591241885439623090928839949743433395165633835698129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (270863000426525817546957141114613713331245578809303521153517521 : Int) * 1535351533073453036490591241885439623090928839949743433395165633835698129 = (270863000426525817546957141114613713331245578809303521153517521 : Int) * 1535351533073453036490591241885439623090928839949743433395165633835698129 := rfl
  have hBridge19 : (q11EdgeS000G005082F01LogP2 * (q11EdgeS000G005082F01LogY ^ 2)) = q11EdgeS000G005082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F01LogY ^ 2) 2 q11EdgeS000G005082F01LogP2 q11EdgeS000G005082F01LogP3 q11EdgeS000G005082F01LogP2_exact hBridge19
theorem q11EdgeS000G005082F01LogP4_exact : (q11EdgeS000G005082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G005082F01LogP4 := by
  have hBridge1 : q11EdgeS000G005082F01LogP4 = N3.frac (175253317021217602127210429761871089006038247583691775773617511074678006564739162561) (1771238740972126927183432935527487823480797052495734432640033801273521066937212402112961193255361) := rfl
  have hBridge2 : q11EdgeS000G005082F01LogP3 = N3.frac (270863000426525817546957141114613713331245578809303521153517521) (1535351533073453036490591241885439623090928839949743433395165633835698129) := rfl
  have hBridge3 : q11EdgeS000G005082F01LogY = N3.frac (-25436554329) (1074075073447) := rfl
  have hInt4 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25436554329 : Int) * (-25436554329 : Int) * (1153637263400178444461809 : Int) = (647018296132168640241 : Int) * 1074075073447 * 1074075073447 := rfl
  have hBridge8 : (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) = N3.frac (647018296132168640241) (1153637263400178444461809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F01LogY ^ 2) = (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) := pow_two q11EdgeS000G005082F01LogY
  have hBridge10 : (q11EdgeS000G005082F01LogY ^ 2) = N3.frac (647018296132168640241) (1153637263400178444461809) := hBridge9.trans hBridge8
  have hInt11 : (1535351533073453036490591241885439623090928839949743433395165633835698129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1771238740972126927183432935527487823480797052495734432640033801273521066937212402112961193255361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (270863000426525817546957141114613713331245578809303521153517521 : Int) * (647018296132168640241 : Int) * (1771238740972126927183432935527487823480797052495734432640033801273521066937212402112961193255361 : Int) = (175253317021217602127210429761871089006038247583691775773617511074678006564739162561 : Int) * 1535351533073453036490591241885439623090928839949743433395165633835698129 * 1153637263400178444461809 := rfl
  have hBridge15 : (q11EdgeS000G005082F01LogP3 * (q11EdgeS000G005082F01LogY ^ 2)) = N3.frac (175253317021217602127210429761871089006038247583691775773617511074678006564739162561) (1771238740972126927183432935527487823480797052495734432640033801273521066937212402112961193255361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1771238740972126927183432935527487823480797052495734432640033801273521066937212402112961193255361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1771238740972126927183432935527487823480797052495734432640033801273521066937212402112961193255361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175253317021217602127210429761871089006038247583691775773617511074678006564739162561 : Int) * 1771238740972126927183432935527487823480797052495734432640033801273521066937212402112961193255361 = (175253317021217602127210429761871089006038247583691775773617511074678006564739162561 : Int) * 1771238740972126927183432935527487823480797052495734432640033801273521066937212402112961193255361 := rfl
  have hBridge19 : (q11EdgeS000G005082F01LogP3 * (q11EdgeS000G005082F01LogY ^ 2)) = q11EdgeS000G005082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F01LogY ^ 2) 3 q11EdgeS000G005082F01LogP3 q11EdgeS000G005082F01LogP4 q11EdgeS000G005082F01LogP3_exact hBridge19
theorem q11EdgeS000G005082F01LogP5_exact : (q11EdgeS000G005082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G005082F01LogP5 := by
  have hBridge1 : q11EdgeS000G005082F01LogP5 = N3.frac (113392102570579001381972898517281469388450939924284329571835129622152984836561297379255262708528425217201) (2043367013963462031697214663506350972779610221652152042667079186635784919338389757123728962988602968873641155334349008049) := rfl
  have hBridge2 : q11EdgeS000G005082F01LogP4 = N3.frac (175253317021217602127210429761871089006038247583691775773617511074678006564739162561) (1771238740972126927183432935527487823480797052495734432640033801273521066937212402112961193255361) := rfl
  have hBridge3 : q11EdgeS000G005082F01LogY = N3.frac (-25436554329) (1074075073447) := rfl
  have hInt4 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25436554329 : Int) * (-25436554329 : Int) * (1153637263400178444461809 : Int) = (647018296132168640241 : Int) * 1074075073447 * 1074075073447 := rfl
  have hBridge8 : (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) = N3.frac (647018296132168640241) (1153637263400178444461809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F01LogY ^ 2) = (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) := pow_two q11EdgeS000G005082F01LogY
  have hBridge10 : (q11EdgeS000G005082F01LogY ^ 2) = N3.frac (647018296132168640241) (1153637263400178444461809) := hBridge9.trans hBridge8
  have hInt11 : (1771238740972126927183432935527487823480797052495734432640033801273521066937212402112961193255361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2043367013963462031697214663506350972779610221652152042667079186635784919338389757123728962988602968873641155334349008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175253317021217602127210429761871089006038247583691775773617511074678006564739162561 : Int) * (647018296132168640241 : Int) * (2043367013963462031697214663506350972779610221652152042667079186635784919338389757123728962988602968873641155334349008049 : Int) = (113392102570579001381972898517281469388450939924284329571835129622152984836561297379255262708528425217201 : Int) * 1771238740972126927183432935527487823480797052495734432640033801273521066937212402112961193255361 * 1153637263400178444461809 := rfl
  have hBridge15 : (q11EdgeS000G005082F01LogP4 * (q11EdgeS000G005082F01LogY ^ 2)) = N3.frac (113392102570579001381972898517281469388450939924284329571835129622152984836561297379255262708528425217201) (2043367013963462031697214663506350972779610221652152042667079186635784919338389757123728962988602968873641155334349008049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2043367013963462031697214663506350972779610221652152042667079186635784919338389757123728962988602968873641155334349008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2043367013963462031697214663506350972779610221652152042667079186635784919338389757123728962988602968873641155334349008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113392102570579001381972898517281469388450939924284329571835129622152984836561297379255262708528425217201 : Int) * 2043367013963462031697214663506350972779610221652152042667079186635784919338389757123728962988602968873641155334349008049 = (113392102570579001381972898517281469388450939924284329571835129622152984836561297379255262708528425217201 : Int) * 2043367013963462031697214663506350972779610221652152042667079186635784919338389757123728962988602968873641155334349008049 := rfl
  have hBridge19 : (q11EdgeS000G005082F01LogP4 * (q11EdgeS000G005082F01LogY ^ 2)) = q11EdgeS000G005082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F01LogY ^ 2) 4 q11EdgeS000G005082F01LogP4 q11EdgeS000G005082F01LogP5 q11EdgeS000G005082F01LogP4_exact hBridge19
theorem q11EdgeS000G005082F01LogP6_exact : (q11EdgeS000G005082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G005082F01LogP6 := by
  have hBridge1 : q11EdgeS000G005082F01LogP6 = N3.frac (73366765000060125218367177261555400723034266078346842498202214495638302913461669246602804123567411305026257584550511253985441) (2357304330111002553364063755180055199926871161257647230377940783611665133806950906076040953502054436439126449770514138141042763984792676814100641) := rfl
  have hBridge2 : q11EdgeS000G005082F01LogP5 = N3.frac (113392102570579001381972898517281469388450939924284329571835129622152984836561297379255262708528425217201) (2043367013963462031697214663506350972779610221652152042667079186635784919338389757123728962988602968873641155334349008049) := rfl
  have hBridge3 : q11EdgeS000G005082F01LogY = N3.frac (-25436554329) (1074075073447) := rfl
  have hInt4 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25436554329 : Int) * (-25436554329 : Int) * (1153637263400178444461809 : Int) = (647018296132168640241 : Int) * 1074075073447 * 1074075073447 := rfl
  have hBridge8 : (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) = N3.frac (647018296132168640241) (1153637263400178444461809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F01LogY ^ 2) = (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) := pow_two q11EdgeS000G005082F01LogY
  have hBridge10 : (q11EdgeS000G005082F01LogY ^ 2) = N3.frac (647018296132168640241) (1153637263400178444461809) := hBridge9.trans hBridge8
  have hInt11 : (2043367013963462031697214663506350972779610221652152042667079186635784919338389757123728962988602968873641155334349008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2357304330111002553364063755180055199926871161257647230377940783611665133806950906076040953502054436439126449770514138141042763984792676814100641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113392102570579001381972898517281469388450939924284329571835129622152984836561297379255262708528425217201 : Int) * (647018296132168640241 : Int) * (2357304330111002553364063755180055199926871161257647230377940783611665133806950906076040953502054436439126449770514138141042763984792676814100641 : Int) = (73366765000060125218367177261555400723034266078346842498202214495638302913461669246602804123567411305026257584550511253985441 : Int) * 2043367013963462031697214663506350972779610221652152042667079186635784919338389757123728962988602968873641155334349008049 * 1153637263400178444461809 := rfl
  have hBridge15 : (q11EdgeS000G005082F01LogP5 * (q11EdgeS000G005082F01LogY ^ 2)) = N3.frac (73366765000060125218367177261555400723034266078346842498202214495638302913461669246602804123567411305026257584550511253985441) (2357304330111002553364063755180055199926871161257647230377940783611665133806950906076040953502054436439126449770514138141042763984792676814100641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2357304330111002553364063755180055199926871161257647230377940783611665133806950906076040953502054436439126449770514138141042763984792676814100641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2357304330111002553364063755180055199926871161257647230377940783611665133806950906076040953502054436439126449770514138141042763984792676814100641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73366765000060125218367177261555400723034266078346842498202214495638302913461669246602804123567411305026257584550511253985441 : Int) * 2357304330111002553364063755180055199926871161257647230377940783611665133806950906076040953502054436439126449770514138141042763984792676814100641 = (73366765000060125218367177261555400723034266078346842498202214495638302913461669246602804123567411305026257584550511253985441 : Int) * 2357304330111002553364063755180055199926871161257647230377940783611665133806950906076040953502054436439126449770514138141042763984792676814100641 := rfl
  have hBridge19 : (q11EdgeS000G005082F01LogP5 * (q11EdgeS000G005082F01LogY ^ 2)) = q11EdgeS000G005082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F01LogY ^ 2) 5 q11EdgeS000G005082F01LogP5 q11EdgeS000G005082F01LogP6 q11EdgeS000G005082F01LogP5_exact hBridge19
def q11EdgeS000G005082F01LogPositive : QI := ⟨((2996405899663 : Rat) / 1099511627776), ((2996405899665 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G005082F01LogPositive_exact : logPos q11EdgeS000G005082F01LogArgument q11EdgeS000G005082F01LogK = q11EdgeS000G005082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G005082F01LogArgument q11EdgeS000G005082F01LogK q11EdgeS000G005082F01LogDown q11EdgeS000G005082F01LogUp q11EdgeS000G005082F01LogY q11EdgeS000G005082F01LogH0 q11EdgeS000G005082F01LogP6 q11EdgeS000G005082F01LogPositive
    q11EdgeS000G005082F01LogDown_exact q11EdgeS000G005082F01LogUp_exact q11EdgeS000G005082F01LogY_exact q11EdgeS000G005082F01LogH0_exact q11EdgeS000G005082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F01LogDown = N3.frac (524319259559) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G005082F01LogUp = N3.frac (1048638519119) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G005082F01LogY = N3.frac (-25436554329) (1074075073447) := rfl
  have hBridge7 : q11EdgeS000G005082F01LogH0 = N3.frac (786843422950991384746239126299538573950010161208208364572005508875453999116415405887224861743665931476168485107251589503308) (786696300375932882203427645449945124520149935336078536426825486854777193945280056492635650750612143016351844803724368098865) := rfl
  have hBridge8 : q11EdgeS000G005082F01LogP6 = N3.frac (73366765000060125218367177261555400723034266078346842498202214495638302913461669246602804123567411305026257584550511253985441) (2357304330111002553364063755180055199926871161257647230377940783611665133806950906076040953502054436439126449770514138141042763984792676814100641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (524319259559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524319259558 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G005082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1074075073447 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074075073446 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25436554329 : Int) * 1 < (0 : Int) * 1074075073447 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25436554328 rfl
  have hBridge16 : q11EdgeS000G005082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G005082F01LogY) = N3.frac (25436554329) (1074075073447) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25436554329) (1074075073447))
  have hInt18 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (786696300375932882203427645449945124520149935336078536426825486854777193945280056492635650750612143016351844803724368098865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (844970886606763284163788947481800084981099602427550854641602849734596347609597240376311945794574378190498175829554195964932088632337655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25436554329 : Int) * (786843422950991384746239126299538573950010161208208364572005508875453999116415405887224861743665931476168485107251589503308 : Int) * (844970886606763284163788947481800084981099602427550854641602849734596347609597240376311945794574378190498175829554195964932088632337655 : Int) = (-20014585476309217862508653414543705663910617595674640346188056958997777343065018467582981642782272137619950840188232448272500067220332 : Int) * 1074075073447 * 786696300375932882203427645449945124520149935336078536426825486854777193945280056492635650750612143016351844803724368098865 := rfl
  have hBridge22 : (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogH0) = N3.frac (-20014585476309217862508653414543705663910617595674640346188056958997777343065018467582981642782272137619950840188232448272500067220332) (844970886606763284163788947481800084981099602427550854641602849734596347609597240376311945794574378190498175829554195964932088632337655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (844970886606763284163788947481800084981099602427550854641602849734596347609597240376311945794574378190498175829554195964932088632337655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (844970886606763284163788947481800084981099602427550854641602849734596347609597240376311945794574378190498175829554195964932088632337655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-20014585476309217862508653414543705663910617595674640346188056958997777343065018467582981642782272137619950840188232448272500067220332 : Int) * (844970886606763284163788947481800084981099602427550854641602849734596347609597240376311945794574378190498175829554195964932088632337655 : Int) = (-40029170952618435725017306829087411327821235191349280692376113917995554686130036935165963285564544275239901680376464896545000134440664 : Int) * 1 * 844970886606763284163788947481800084981099602427550854641602849734596347609597240376311945794574378190498175829554195964932088632337655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogH0)) = N3.frac (-40029170952618435725017306829087411327821235191349280692376113917995554686130036935165963285564544275239901680376464896545000134440664) (844970886606763284163788947481800084981099602427550854641602849734596347609597240376311945794574378190498175829554195964932088632337655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2357304330111002553364063755180055199926871161257647230377940783611665133806950906076040953502054436439126449770514138141042763984792676814100641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2531921821500906201167311314775408415570968411556713629858602876726315962519669877162746885699699030683746934681785329218792410772134080740172879947324779527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25436554329 : Int) * (73366765000060125218367177261555400723034266078346842498202214495638302913461669246602804123567411305026257584550511253985441 : Int) * (2531921821500906201167311314775408415570968411556713629858602876726315962519669877162746885699699030683746934681785329218792410772134080740172879947324779527 : Int) = (1866197703867005063383539693083927393534826990830511229711126713846415025591626735250240725772867686954189191820967390556726587771524089 : Int) * 1074075073447 * 2357304330111002553364063755180055199926871161257647230377940783611665133806950906076040953502054436439126449770514138141042763984792676814100641 := rfl
  have hBridge32 : ((-q11EdgeS000G005082F01LogY) * q11EdgeS000G005082F01LogP6) = N3.frac (1866197703867005063383539693083927393534826990830511229711126713846415025591626735250240725772867686954189191820967390556726587771524089) (2531921821500906201167311314775408415570968411556713629858602876726315962519669877162746885699699030683746934681785329218792410772134080740172879947324779527) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1074075073447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25436554329 : Int) * (-25436554329 : Int) * (1153637263400178444461809 : Int) = (647018296132168640241 : Int) * 1074075073447 * 1074075073447 := rfl
  have hBridge37 : (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) = N3.frac (647018296132168640241) (1153637263400178444461809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G005082F01LogY ^ 2) = (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogY) := pow_two q11EdgeS000G005082F01LogY
  have hBridge39 : (q11EdgeS000G005082F01LogY ^ 2) = N3.frac (647018296132168640241) (1153637263400178444461809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1153637263400178444461809 - (647018296132168640241 : Int) * 1) * (1153637263400178444461809 : Int) = (1152990245104046275821568 : Int) * 1 * 1153637263400178444461809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G005082F01LogY ^ 2)) = N3.frac (1152990245104046275821568) (1153637263400178444461809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2531921821500906201167311314775408415570968411556713629858602876726315962519669877162746885699699030683746934681785329218792410772134080740172879947324779527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1153637263400178444461809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2530501791310429328815828024875550235685471527568932067266235633438737051680406610859595848837583048727268520429844750589497180782511958134694490229811707904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1152990245104046275821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1866197703867005063383539693083927393534826990830511229711126713846415025591626735250240725772867686954189191820967390556726587771524089 : Int) * 1153637263400178444461809 * (2530501791310429328815828024875550235685471527568932067266235633438737051680406610859595848837583048727268520429844750589497180782511958134694490229811707904 : Int) = (1866197703867005063383539693083927393534826990830511229711126713846415025591626735250240725772867686954189191820967390556726587771524089 : Int) * 2531921821500906201167311314775408415570968411556713629858602876726315962519669877162746885699699030683746934681785329218792410772134080740172879947324779527 * (1152990245104046275821568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G005082F01LogY) * q11EdgeS000G005082F01LogP6) / ((1 : Rat) - (q11EdgeS000G005082F01LogY ^ 2))) = N3.frac (1866197703867005063383539693083927393534826990830511229711126713846415025591626735250240725772867686954189191820967390556726587771524089) (2530501791310429328815828024875550235685471527568932067266235633438737051680406610859595848837583048727268520429844750589497180782511958134694490229811707904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2530501791310429328815828024875550235685471527568932067266235633438737051680406610859595848837583048727268520429844750589497180782511958134694490229811707904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1265250895655214664407914012437775117842735763784466033633117816719368525840203305429797924418791524363634260214922375294748590391255979067347245114905853952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1866197703867005063383539693083927393534826990830511229711126713846415025591626735250240725772867686954189191820967390556726587771524089 : Int) * (1265250895655214664407914012437775117842735763784466033633117816719368525840203305429797924418791524363634260214922375294748590391255979067347245114905853952 : Int) = (1866197703867005063383539693083927393534826990830511229711126713846415025591626735250240725772867686954189191820967390556726587771524089 : Int) * 1 * 2530501791310429328815828024875550235685471527568932067266235633438737051680406610859595848837583048727268520429844750589497180782511958134694490229811707904 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G005082F01LogY) * q11EdgeS000G005082F01LogP6) / ((1 : Rat) - (q11EdgeS000G005082F01LogY ^ 2)))) = N3.frac (1866197703867005063383539693083927393534826990830511229711126713846415025591626735250240725772867686954189191820967390556726587771524089) (1265250895655214664407914012437775117842735763784466033633117816719368525840203305429797924418791524363634260214922375294748590391255979067347245114905853952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G005082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G005082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G005082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G005082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1048638519119 : Int) * 549755813888 - (524319259559 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G005082F01LogUp - q11EdgeS000G005082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048638519118 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (524319259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1048638519118 : Int) = (1 : Int) * 1099511627776 * (524319259559 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G005082F01LogUp - q11EdgeS000G005082F01LogDown) / q11EdgeS000G005082F01LogDown) = N3.frac (1) (1048638519118) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (844970886606763284163788947481800084981099602427550854641602849734596347609597240376311945794574378190498175829554195964932088632337655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1265250895655214664407914012437775117842735763784466033633117816719368525840203305429797924418791524363634260214922375294748590391255979067347245114905853952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (487121594827257645797046894788543420369453269057019422948750359436956882448478272590472200901234736879999190182745114488478207300633551940928689369238753771520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-40029170952618435725017306829087411327821235191349280692376113917995554686130036935165963285564544275239901680376464896545000134440664 : Int) * 1265250895655214664407914012437775117842735763784466033633117816719368525840203305429797924418791524363634260214922375294748590391255979067347245114905853952 - (1866197703867005063383539693083927393534826990830511229711126713846415025591626735250240725772867686954189191820967390556726587771524089 : Int) * 844970886606763284163788947481800084981099602427550854641602849734596347609597240376311945794574378190498175829554195964932088632337655) * (487121594827257645797046894788543420369453269057019422948750359436956882448478272590472200901234736879999190182745114488478207300633551940928689369238753771520 : Int) = (-23076621813985649880693132558401529749957666189081671428216281717527349772683344524214094537540269312382534629792129042292876175066609080019546220381410494841 : Int) * 844970886606763284163788947481800084981099602427550854641602849734596347609597240376311945794574378190498175829554195964932088632337655 * 1265250895655214664407914012437775117842735763784466033633117816719368525840203305429797924418791524363634260214922375294748590391255979067347245114905853952 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082F01LogY) * q11EdgeS000G005082F01LogP6) / ((1 : Rat) - (q11EdgeS000G005082F01LogY ^ 2))))) = N3.frac (-23076621813985649880693132558401529749957666189081671428216281717527349772683344524214094537540269312382534629792129042292876175066609080019546220381410494841) (487121594827257645797046894788543420369453269057019422948750359436956882448478272590472200901234736879999190182745114488478207300633551940928689369238753771520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G005082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (487121594827257645797046894788543420369453269057019422948750359436956882448478272590472200901234736879999190182745114488478207300633551940928689369238753771520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (46455535395360722140984239081243841206498457818700735373377834266372383351180865534827442255137895286559981363558303307388134698928218072979802071498752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-23076621813985649880693132558401529749957666189081671428216281717527349772683344524214094537540269312382534629792129042292876175066609080019546220381410494841 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 487121594827257645797046894788543420369453269057019422948750359436956882448478272590472200901234736879999190182745114488478207300633551940928689369238753771520) * (46455535395360722140984239081243841206498457818700735373377834266372383351180865534827442255137895286559981363558303307388134698928218072979802071498752000000000000000000000 : Int) = (126601335369446282953926053410431518091728845728644129013959662756785592634582581044694686964100981032599134223794996738998121164252825141772492845147523565263318960548874711 : Int) * 487121594827257645797046894788543420369453269057019422948750359436956882448478272590472200901234736879999190182745114488478207300633551940928689369238753771520 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082F01LogY) * q11EdgeS000G005082F01LogP6) / ((1 : Rat) - (q11EdgeS000G005082F01LogY ^ 2))))) + ((q11EdgeS000G005082F01LogK : Rat) * L2.lo)) = N3.frac (126601335369446282953926053410431518091728845728644129013959662756785592634582581044694686964100981032599134223794996738998121164252825141772492845147523565263318960548874711) (46455535395360722140984239081243841206498457818700735373377834266372383351180865534827442255137895286559981363558303307388134698928218072979802071498752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (844970886606763284163788947481800084981099602427550854641602849734596347609597240376311945794574378190498175829554195964932088632337655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1265250895655214664407914012437775117842735763784466033633117816719368525840203305429797924418791524363634260214922375294748590391255979067347245114905853952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (487121594827257645797046894788543420369453269057019422948750359436956882448478272590472200901234736879999190182745114488478207300633551940928689369238753771520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-40029170952618435725017306829087411327821235191349280692376113917995554686130036935165963285564544275239901680376464896545000134440664 : Int) * 1265250895655214664407914012437775117842735763784466033633117816719368525840203305429797924418791524363634260214922375294748590391255979067347245114905853952 + (1866197703867005063383539693083927393534826990830511229711126713846415025591626735250240725772867686954189191820967390556726587771524089 : Int) * 844970886606763284163788947481800084981099602427550854641602849734596347609597240376311945794574378190498175829554195964932088632337655) * (487121594827257645797046894788543420369453269057019422948750359436956882448478272590472200901234736879999190182745114488478207300633551940928689369238753771520 : Int) = (-23076621813985649879256160326423935851152340625407047335194464934587856125805776954552354967834716726239849270947020923338150497364464189290866747797336946311 : Int) * 844970886606763284163788947481800084981099602427550854641602849734596347609597240376311945794574378190498175829554195964932088632337655 * 1265250895655214664407914012437775117842735763784466033633117816719368525840203305429797924418791524363634260214922375294748590391255979067347245114905853952 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082F01LogY) * q11EdgeS000G005082F01LogP6) / ((1 : Rat) - (q11EdgeS000G005082F01LogY ^ 2))))) = N3.frac (-23076621813985649879256160326423935851152340625407047335194464934587856125805776954552354967834716726239849270947020923338150497364464189290866747797336946311) (487121594827257645797046894788543420369453269057019422948750359436956882448478272590472200901234736879999190182745114488478207300633551940928689369238753771520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (487121594827257645797046894788543420369453269057019422948750359436956882448478272590472200901234736879999190182745114488478207300633551940928689369238753771520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048638519118 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (487121594827257645797046894788543420369453269057019422948750359436956882448478272590472200901234736879999190182745114488478207300633551940928689369238753771520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-23076621813985649879256160326423935851152340625407047335194464934587856125805776954552354967834716726239849270947020923338150497364464189290866747797336946311 : Int) * 1048638519118 + (1 : Int) * 487121594827257645797046894788543420369453269057019422948750359436956882448478272590472200901234736879999190182745114488478207300633551940928689369238753771520) * (487121594827257645797046894788543420369453269057019422948750359436956882448478272590472200901234736879999190182745114488478207300633551940928689369238753771520 : Int) = (-23076621813521122221777994218533116236831624731620955358164713493939851768605073774681088673671758577083776094810352081976794600797557503398148207476782593671 : Int) * 487121594827257645797046894788543420369453269057019422948750359436956882448478272590472200901234736879999190182745114488478207300633551940928689369238753771520 * 1048638519118 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082F01LogY) * q11EdgeS000G005082F01LogP6) / ((1 : Rat) - (q11EdgeS000G005082F01LogY ^ 2))))) + ((q11EdgeS000G005082F01LogUp - q11EdgeS000G005082F01LogDown) / q11EdgeS000G005082F01LogDown)) = N3.frac (-23076621813521122221777994218533116236831624731620955358164713493939851768605073774681088673671758577083776094810352081976794600797557503398148207476782593671) (487121594827257645797046894788543420369453269057019422948750359436956882448478272590472200901234736879999190182745114488478207300633551940928689369238753771520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G005082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (487121594827257645797046894788543420369453269057019422948750359436956882448478272590472200901234736879999190182745114488478207300633551940928689369238753771520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (46455535395360722140984239081243841206498457818700735373377834266372383351180865534827442255137895286559981363558303307388134698928218072979802071498752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-23076621813521122221777994218533116236831624731620955358164713493939851768605073774681088673671758577083776094810352081976794600797557503398148207476782593671 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 487121594827257645797046894788543420369453269057019422948750359436956882448478272590472200901234736879999190182745114488478207300633551940928689369238753771520) * (46455535395360722140984239081243841206498457818700735373377834266372383351180865534827442255137895286559981363558303307388134698928218072979802071498752000000000000000000000 : Int) = (126601335369490583763868644573988326954063500444812998962492661919441954757678405494928225915370361966900572301586851207137395602634023265187038938335538750517770212291900969 : Int) * 487121594827257645797046894788543420369453269057019422948750359436956882448478272590472200901234736879999190182745114488478207300633551940928689369238753771520 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082F01LogY) * q11EdgeS000G005082F01LogP6) / ((1 : Rat) - (q11EdgeS000G005082F01LogY ^ 2))))) + ((q11EdgeS000G005082F01LogUp - q11EdgeS000G005082F01LogDown) / q11EdgeS000G005082F01LogDown)) + ((q11EdgeS000G005082F01LogK : Rat) * L2.hi)) = N3.frac (126601335369490583763868644573988326954063500444812998962492661919441954757678405494928225915370361966900572301586851207137395602634023265187038938335538750517770212291900969) (46455535395360722140984239081243841206498457818700735373377834266372383351180865534827442255137895286559981363558303307388134698928218072979802071498752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46455535395360722140984239081243841206498457818700735373377834266372383351180865534827442255137895286559981363558303307388134698928218072979802071498752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996405899663 : Int) * 46455535395360722140984239081243841206498457818700735373377834266372383351180865534827442255137895286559981363558303307388134698928218072979802071498752000000000000000000000 ≤ (126601335369446282953926053410431518091728845728644129013959662756785592634582581044694686964100981032599134223794996738998121164252825141772492845147523565263318960548874711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12979883194674166701138116175653586849057559338640920765279624302105768432046102869790621342527240407715831892263833439865117612471564752578100756270224377377559896691572736 rfl
  have hInt115 : (126601335369446282953926053410431518091728845728644129013959662756785592634582581044694686964100981032599134223794996738998121164252825141772492845147523565263318960548874711 : Int) * 1099511627776 < ((2996405899663 : Int)+1) * 46455535395360722140984239081243841206498457818700735373377834266372383351180865534827442255137895286559981363558303307388134698928218072979802071498752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33475652200686555439846122905590254357440898480059814608098209964266614919134762665036820912610654878844149471294469867523017086456653320401701315228527622622440103308427263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082F01LogY) * q11EdgeS000G005082F01LogP6) / ((1 : Rat) - (q11EdgeS000G005082F01LogY ^ 2))))) + ((q11EdgeS000G005082F01LogK : Rat) * L2.lo))) = N3.frac (2996405899663) 1099511627776 := root129_rdn_cert (2996405899663 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46455535395360722140984239081243841206498457818700735373377834266372383351180865534827442255137895286559981363558303307388134698928218072979802071498752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996405899665 : Int)-1) * 46455535395360722140984239081243841206498457818700735373377834266372383351180865534827442255137895286559981363558303307388134698928218072979802071498752000000000000000000000 < (126601335369490583763868644573988326954063500444812998962492661919441954757678405494928225915370361966900572301586851207137395602634023265187038938335538750517770212291900969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15233603451087059913774639168088648272308565129907437975443500123334610785883952994260151628983239491746272506217897752576341982227460836934260238499360930993118086581714943 rfl
  have hInt119 : (126601335369490583763868644573988326954063500444812998962492661919441954757678405494928225915370361966900572301586851207137395602634023265187038938335538750517770212291900969 : Int) * 1099511627776 ≤ (2996405899665 : Int) * 46455535395360722140984239081243841206498457818700735373377834266372383351180865534827442255137895286559981363558303307388134698928218072979802071498752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31221931944273662227209599913155192934189892688793297397934334143037772565296912540567290626154655794813708857340405554811792716700757236045541832999391069006881913418285056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082F01LogY) * q11EdgeS000G005082F01LogP6) / ((1 : Rat) - (q11EdgeS000G005082F01LogY ^ 2))))) + ((q11EdgeS000G005082F01LogUp - q11EdgeS000G005082F01LogDown) / q11EdgeS000G005082F01LogDown)) + ((q11EdgeS000G005082F01LogK : Rat) * L2.hi))) = N3.frac (2996405899665) 1099511627776 := root129_rup_cert (2996405899665 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G005082F01LogPositive.lo = N3.frac (2996405899663) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G005082F01LogPositive.hi = N3.frac (2996405899665) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996405899663 : Int) * 1099511627776 = (2996405899663 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082F01LogY) * q11EdgeS000G005082F01LogP6) / ((1 : Rat) - (q11EdgeS000G005082F01LogY ^ 2))))) + ((q11EdgeS000G005082F01LogK : Rat) * L2.lo))) = q11EdgeS000G005082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996405899665 : Int) * 1099511627776 = (2996405899665 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G005082F01LogY * q11EdgeS000G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082F01LogY) * q11EdgeS000G005082F01LogP6) / ((1 : Rat) - (q11EdgeS000G005082F01LogY ^ 2))))) + ((q11EdgeS000G005082F01LogUp - q11EdgeS000G005082F01LogDown) / q11EdgeS000G005082F01LogDown)) + ((q11EdgeS000G005082F01LogK : Rat) * L2.hi))) = q11EdgeS000G005082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G005082F01LogValue : QI := ⟨((2996405899663 : Rat) / 1099511627776), ((2996405899665 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G005082F01LogValue_exact : logI q11EdgeS000G005082F01LogArgument = q11EdgeS000G005082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G005082F01LogArgument q11EdgeS000G005082F01LogK q11EdgeS000G005082F01LogPositive q11EdgeS000G005082F01LogValue q11EdgeS000G005082F01LogK_exact q11EdgeS000G005082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F01LogArgument = N3.frac (93141125173145777766735439945991700742361) (6103732857230893568861166513834025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6103732857230893568861166513834025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103732857230893568861166513834024999999 rfl
  have hInt7 : (0 : Int) * 6103732857230893568861166513834025000000 < (93141125173145777766735439945991700742361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93141125173145777766735439945991700742360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G005082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082F01LogPositive.lo = N3.frac (2996405899663) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G005082F01LogPositive.hi = N3.frac (2996405899665) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G005082F01LogValue.lo = N3.frac (2996405899663) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G005082F01LogValue.hi = N3.frac (2996405899665) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2996405899663 : Int) * 1099511627776 = (2996405899663 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G005082F01LogPositive.lo = q11EdgeS000G005082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2996405899665 : Int) * 1099511627776 = (2996405899665 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G005082F01LogPositive.hi = q11EdgeS000G005082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G005082F01AtanMagnitude : Rat := ((305189376591720215269 : Rat) / 754711006250000000)
def q11EdgeS000G005082F01AtanReduced : Rat := ((754711006250000000 : Rat) / 305189376591720215269)
def q11EdgeS000G005082F01AtanRatio : Rat := ((754711006250000000 : Rat) / 305189376591720215269)
def q11EdgeS000G005082F01AtanDown : Rat := ((2719011835 : Rat) / 1099511627776)
def q11EdgeS000G005082F01AtanUp : Rat := ((679752959 : Rat) / 274877906944)
def q11EdgeS000G005082F01AtanIndex : Nat := 0
theorem q11EdgeS000G005082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G005082F01AtanArgument = q11EdgeS000G005082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G005082F01AtanArgument = N3.frac (305189376591720215269) (754711006250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (0 : Int) * 754711006250000000 ≤ (305189376591720215269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305189376591720215269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G005082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G005082F01AtanMagnitude = N3.frac (305189376591720215269) (754711006250000000) := rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305189376591720215269 : Int) * 754711006250000000 = (305189376591720215269 : Int) * 754711006250000000 := rfl
  have hBridge11 : q11EdgeS000G005082F01AtanArgument = q11EdgeS000G005082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G005082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G005082F01AtanMagnitude = q11EdgeS000G005082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G005082F01AtanMagnitude = N3.frac (305189376591720215269) (754711006250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (1 : Int) * 754711006250000000 < (305189376591720215269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304434665585470215268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G005082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (305189376591720215269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305189376591720215269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 754711006250000000 * (305189376591720215269 : Int) = (754711006250000000 : Int) * 1 * (305189376591720215269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G005082F01AtanMagnitude) = N3.frac (754711006250000000) (305189376591720215269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G005082F01AtanReduced = N3.frac (754711006250000000) (305189376591720215269) := rfl
  have hInt14 : (305189376591720215269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (305189376591720215269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (754711006250000000 : Int) * 305189376591720215269 = (754711006250000000 : Int) * 305189376591720215269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G005082F01AtanMagnitude) = q11EdgeS000G005082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G005082F01AtanIndex_exact : atIdx q11EdgeS000G005082F01AtanReduced = q11EdgeS000G005082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G005082F01AtanReduced = N3.frac (754711006250000000) (305189376591720215269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (305189376591720215269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305189376591720215268 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (754711006250000000 : Int) * 8 < (1 : Int) * 305189376591720215269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299151688541720215268 rfl
  have hBridge13 : q11EdgeS000G005082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G005082F01AtanIndex]
theorem q11EdgeS000G005082F01AtanRatio_exact : (q11EdgeS000G005082F01AtanReduced - (q11EdgeS000G005082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G005082F01AtanReduced * ((q11EdgeS000G005082F01AtanIndex : Rat) / 4)) = q11EdgeS000G005082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G005082F01AtanReduced = N3.frac (754711006250000000) (305189376591720215269) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G005082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G005082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G005082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G005082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (305189376591720215269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (305189376591720215269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((754711006250000000 : Int) * 1 - (0 : Int) * 305189376591720215269) * (305189376591720215269 : Int) = (754711006250000000 : Int) * 305189376591720215269 * 1 := rfl
  have hBridge16 : (q11EdgeS000G005082F01AtanReduced - ((q11EdgeS000G005082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (754711006250000000) (305189376591720215269) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (305189376591720215269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (754711006250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 305189376591720215269 * 1 := rfl
  have hBridge22 : (q11EdgeS000G005082F01AtanReduced * ((q11EdgeS000G005082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G005082F01AtanReduced * ((q11EdgeS000G005082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (305189376591720215269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305189376591720215269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (754711006250000000 : Int) * 1 * (305189376591720215269 : Int) = (754711006250000000 : Int) * 305189376591720215269 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082F01AtanReduced - ((q11EdgeS000G005082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082F01AtanReduced * ((q11EdgeS000G005082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (754711006250000000) (305189376591720215269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G005082F01AtanRatio = N3.frac (754711006250000000) (305189376591720215269) := rfl
  have hInt35 : (305189376591720215269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (305189376591720215269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (754711006250000000 : Int) * 305189376591720215269 = (754711006250000000 : Int) * 305189376591720215269 := rfl
  have hBridge38 : ((q11EdgeS000G005082F01AtanReduced - ((q11EdgeS000G005082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082F01AtanReduced * ((q11EdgeS000G005082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G005082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G005082F01AtanDown_exact : rdn q11EdgeS000G005082F01AtanRatio = q11EdgeS000G005082F01AtanDown := by
  have hBridge1 : q11EdgeS000G005082F01AtanRatio = N3.frac (754711006250000000) (305189376591720215269) := rfl
  have hInt2 : 0 < (305189376591720215269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2719011835 : Int) * 305189376591720215269 ≤ (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113241181274841291385 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 < ((2719011835 : Int)+1) * 305189376591720215269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191948195316878923883 rfl
  have hBridge5 : (rdn q11EdgeS000G005082F01AtanRatio) = N3.frac (2719011835) 1099511627776 := root129_rdn_cert (2719011835 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082F01AtanDown = N3.frac (2719011835) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2719011835 : Int) * 1099511627776 = (2719011835 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G005082F01AtanRatio) = q11EdgeS000G005082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G005082F01AtanUp_exact : rup q11EdgeS000G005082F01AtanRatio = q11EdgeS000G005082F01AtanUp := by
  have hBridge1 : q11EdgeS000G005082F01AtanRatio = N3.frac (754711006250000000) (305189376591720215269) := rfl
  have hInt2 : 0 < (305189376591720215269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2719011836 : Int)-1) * 305189376591720215269 < (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113241181274841291384 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 ≤ (2719011836 : Int) * 305189376591720215269 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191948195316878923884 rfl
  have hBridge5 : (rup q11EdgeS000G005082F01AtanRatio) = N3.frac (2719011836) 1099511627776 := root129_rup_cert (2719011836 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082F01AtanUp = N3.frac (679752959) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2719011836 : Int) * 274877906944 = (679752959 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G005082F01AtanRatio) = q11EdgeS000G005082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G005082F01AtanH0 : Rat := ((1789495517712751668264130841822864374307458909827709252155818757696307131460624344384617673328098397343609749693077155601593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G005082F01AtanH1 : Rat := ((493411194864599910120394656479535077030453435769236268163349538109396495225117469633769289448792671 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G005082F01AtanH2 : Rat := ((1224419667482119416053359326224435635927181857187699729355214728001993190893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G005082F01AtanH3 : Rat := ((144687973902521180723930509905727627973619344910799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G005082F01AtanH4 : Rat := ((13298117478532691091162911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G005082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082F01AtanP1 : Rat := ((7393025358870067225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G005082F01AtanP2 : Rat := ((54656823956895886279936400076019200625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G005082F01AtanP3 : Rat := ((404079285548628297380944015778742914706146263684512015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G005082F01AtanP4 : Rat := ((2987368405055108087310961719889311213474337507663340213459418863664000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G005082F01AtanP5 : Rat := ((22085690374859640815159791892110676930074848791074592969092675216767043900433320621020009765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G005082F01AtanP6 : Rat := ((163280069009489885573911469728919852749735186019851852619975534002239877028281541897248435592939418285000244140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G005082F01AtanH6_exact : hsum (-q11EdgeS000G005082F01AtanDown ^ 2) 6 0 = q11EdgeS000G005082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G005082F01AtanDown = N3.frac (2719011835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2719011835 : Int) * (2719011835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7393025358870067225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F01AtanDown ^ 2) = (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) := pow_two q11EdgeS000G005082F01AtanDown
  have hBridge8 : (q11EdgeS000G005082F01AtanDown ^ 2) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F01AtanDown ^ 2)) = N3.frac (-7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G005082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G005082F01AtanH5_exact : hsum (-q11EdgeS000G005082F01AtanDown ^ 2) 5 1 = q11EdgeS000G005082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G005082F01AtanDown = N3.frac (2719011835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2719011835 : Int) * (2719011835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7393025358870067225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F01AtanDown ^ 2) = (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) := pow_two q11EdgeS000G005082F01AtanDown
  have hBridge8 : (q11EdgeS000G005082F01AtanDown ^ 2) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F01AtanDown ^ 2)) = N3.frac (-7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7393025358870067225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F01AtanDown ^ 2)) * q11EdgeS000G005082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082F01AtanDown ^ 2)) * q11EdgeS000G005082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082F01AtanDown ^ 2)) * q11EdgeS000G005082F01AtanH6)) = q11EdgeS000G005082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F01AtanDown ^ 2) 5 0 q11EdgeS000G005082F01AtanH6 q11EdgeS000G005082F01AtanH5 q11EdgeS000G005082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c21418cafff5950d : q11EdgeS000G005082F01AtanH4 = N3.frac (13298117478532691091162911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G005082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F01AtanH4_exact : hsum (-q11EdgeS000G005082F01AtanDown ^ 2) 4 2 = q11EdgeS000G005082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G005082F01AtanDown = N3.frac (2719011835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2719011835 : Int) * (2719011835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7393025358870067225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F01AtanDown ^ 2) = (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) := pow_two q11EdgeS000G005082F01AtanDown
  have hBridge8 : (q11EdgeS000G005082F01AtanDown ^ 2) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F01AtanDown ^ 2)) = N3.frac (-7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F01AtanH4 = N3.frac (13298117478532691091162911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c21418cafff5950d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7393025358870067225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7393025358870067225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F01AtanDown ^ 2)) * q11EdgeS000G005082F01AtanH5) = N3.frac (-7393025358870067225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7393025358870067225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298117478532691091162911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082F01AtanDown ^ 2)) * q11EdgeS000G005082F01AtanH5)) = N3.frac (13298117478532691091162911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298117478532691091162911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298117478532691091162911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082F01AtanDown ^ 2)) * q11EdgeS000G005082F01AtanH5)) = q11EdgeS000G005082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F01AtanDown ^ 2) 4 1 q11EdgeS000G005082F01AtanH5 q11EdgeS000G005082F01AtanH4 q11EdgeS000G005082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_77775923af2e3fdf : q11EdgeS000G005082F01AtanH3 = N3.frac (144687973902521180723930509905727627973619344910799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G005082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F01AtanH3_exact : hsum (-q11EdgeS000G005082F01AtanDown ^ 2) 3 3 = q11EdgeS000G005082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G005082F01AtanDown = N3.frac (2719011835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2719011835 : Int) * (2719011835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7393025358870067225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F01AtanDown ^ 2) = (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) := pow_two q11EdgeS000G005082F01AtanDown
  have hBridge8 : (q11EdgeS000G005082F01AtanDown ^ 2) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F01AtanDown ^ 2)) = N3.frac (-7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F01AtanH3 = N3.frac (144687973902521180723930509905727627973619344910799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_77775923af2e3fdf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F01AtanH4 = N3.frac (13298117478532691091162911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c21418cafff5950d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7393025358870067225 : Int) * (13298117478532691091162911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-98313319744025462041219026341567473996691975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F01AtanDown ^ 2)) * q11EdgeS000G005082F01AtanH4) = N3.frac (-98313319744025462041219026341567473996691975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-98313319744025462041219026341567473996691975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687973902521180723930509905727627973619344910799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082F01AtanDown ^ 2)) * q11EdgeS000G005082F01AtanH4)) = N3.frac (144687973902521180723930509905727627973619344910799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687973902521180723930509905727627973619344910799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687973902521180723930509905727627973619344910799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082F01AtanDown ^ 2)) * q11EdgeS000G005082F01AtanH4)) = q11EdgeS000G005082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F01AtanDown ^ 2) 3 2 q11EdgeS000G005082F01AtanH4 q11EdgeS000G005082F01AtanH3 q11EdgeS000G005082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7fed68d70ae0acca : q11EdgeS000G005082F01AtanH2 = N3.frac (1224419667482119416053359326224435635927181857187699729355214728001993190893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G005082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F01AtanH2_exact : hsum (-q11EdgeS000G005082F01AtanDown ^ 2) 2 4 = q11EdgeS000G005082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G005082F01AtanDown = N3.frac (2719011835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2719011835 : Int) * (2719011835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7393025358870067225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F01AtanDown ^ 2) = (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) := pow_two q11EdgeS000G005082F01AtanDown
  have hBridge8 : (q11EdgeS000G005082F01AtanDown ^ 2) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F01AtanDown ^ 2)) = N3.frac (-7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F01AtanH2 = N3.frac (1224419667482119416053359326224435635927181857187699729355214728001993190893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7fed68d70ae0acca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F01AtanH3 = N3.frac (144687973902521180723930509905727627973619344910799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_77775923af2e3fdf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7393025358870067225 : Int) * (144687973902521180723930509905727627973619344910799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1069681860184869573168358081379108252896669420841724611673898758462775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F01AtanDown ^ 2)) * q11EdgeS000G005082F01AtanH3) = N3.frac (-1069681860184869573168358081379108252896669420841724611673898758462775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1069681860184869573168358081379108252896669420841724611673898758462775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224419667482119416053359326224435635927181857187699729355214728001993190893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082F01AtanDown ^ 2)) * q11EdgeS000G005082F01AtanH3)) = N3.frac (1224419667482119416053359326224435635927181857187699729355214728001993190893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224419667482119416053359326224435635927181857187699729355214728001993190893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224419667482119416053359326224435635927181857187699729355214728001993190893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082F01AtanDown ^ 2)) * q11EdgeS000G005082F01AtanH3)) = q11EdgeS000G005082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F01AtanDown ^ 2) 2 3 q11EdgeS000G005082F01AtanH3 q11EdgeS000G005082F01AtanH2 q11EdgeS000G005082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e0fa559ac0fc0776 : q11EdgeS000G005082F01AtanH1 = N3.frac (493411194864599910120394656479535077030453435769236268163349538109396495225117469633769289448792671) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G005082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F01AtanH1_exact : hsum (-q11EdgeS000G005082F01AtanDown ^ 2) 1 5 = q11EdgeS000G005082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G005082F01AtanDown = N3.frac (2719011835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2719011835 : Int) * (2719011835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7393025358870067225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F01AtanDown ^ 2) = (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) := pow_two q11EdgeS000G005082F01AtanDown
  have hBridge8 : (q11EdgeS000G005082F01AtanDown ^ 2) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F01AtanDown ^ 2)) = N3.frac (-7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F01AtanH1 = N3.frac (493411194864599910120394656479535077030453435769236268163349538109396495225117469633769289448792671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e0fa559ac0fc0776
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F01AtanH2 = N3.frac (1224419667482119416053359326224435635927181857187699729355214728001993190893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7fed68d70ae0acca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7393025358870067225 : Int) * (1224419667482119416053359326224435635927181857187699729355214728001993190893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1810433130318912855357645631461442771308895150521694417073297536261430210497421534952633556385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F01AtanDown ^ 2)) * q11EdgeS000G005082F01AtanH2) = N3.frac (-1810433130318912855357645631461442771308895150521694417073297536261430210497421534952633556385) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1810433130318912855357645631461442771308895150521694417073297536261430210497421534952633556385 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493411194864599910120394656479535077030453435769236268163349538109396495225117469633769289448792671 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082F01AtanDown ^ 2)) * q11EdgeS000G005082F01AtanH2)) = N3.frac (493411194864599910120394656479535077030453435769236268163349538109396495225117469633769289448792671) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493411194864599910120394656479535077030453435769236268163349538109396495225117469633769289448792671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493411194864599910120394656479535077030453435769236268163349538109396495225117469633769289448792671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082F01AtanDown ^ 2)) * q11EdgeS000G005082F01AtanH2)) = q11EdgeS000G005082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F01AtanDown ^ 2) 1 4 q11EdgeS000G005082F01AtanH2 q11EdgeS000G005082F01AtanH1 q11EdgeS000G005082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e31c239e38ec02d0 : q11EdgeS000G005082F01AtanH0 = N3.frac (1789495517712751668264130841822864374307458909827709252155818757696307131460624344384617673328098397343609749693077155601593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G005082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F01AtanH0_exact : hsum (-q11EdgeS000G005082F01AtanDown ^ 2) 0 6 = q11EdgeS000G005082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G005082F01AtanDown = N3.frac (2719011835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2719011835 : Int) * (2719011835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7393025358870067225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F01AtanDown ^ 2) = (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) := pow_two q11EdgeS000G005082F01AtanDown
  have hBridge8 : (q11EdgeS000G005082F01AtanDown ^ 2) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F01AtanDown ^ 2)) = N3.frac (-7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F01AtanH0 = N3.frac (1789495517712751668264130841822864374307458909827709252155818757696307131460624344384617673328098397343609749693077155601593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e31c239e38ec02d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F01AtanH1 = N3.frac (493411194864599910120394656479535077030453435769236268163349538109396495225117469633769289448792671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e0fa559ac0fc0776
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7393025358870067225 : Int) * (493411194864599910120394656479535077030453435769236268163349538109396495225117469633769289448792671 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3647801475984367421144375222854603027204602942642235828176386361670597046603493726556495037119841471148484036857307975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F01AtanDown ^ 2)) * q11EdgeS000G005082F01AtanH1) = N3.frac (-3647801475984367421144375222854603027204602942642235828176386361670597046603493726556495037119841471148484036857307975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3647801475984367421144375222854603027204602942642235828176386361670597046603493726556495037119841471148484036857307975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789495517712751668264130841822864374307458909827709252155818757696307131460624344384617673328098397343609749693077155601593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082F01AtanDown ^ 2)) * q11EdgeS000G005082F01AtanH1)) = N3.frac (1789495517712751668264130841822864374307458909827709252155818757696307131460624344384617673328098397343609749693077155601593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789495517712751668264130841822864374307458909827709252155818757696307131460624344384617673328098397343609749693077155601593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789495517712751668264130841822864374307458909827709252155818757696307131460624344384617673328098397343609749693077155601593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082F01AtanDown ^ 2)) * q11EdgeS000G005082F01AtanH1)) = q11EdgeS000G005082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F01AtanDown ^ 2) 0 5 q11EdgeS000G005082F01AtanH1 q11EdgeS000G005082F01AtanH0 q11EdgeS000G005082F01AtanH1_exact hBridge33
theorem q11EdgeS000G005082F01AtanP0_exact : (q11EdgeS000G005082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G005082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G005082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_60e5259c0d20f9a5 : q11EdgeS000G005082F01AtanP1 = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G005082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F01AtanP1_exact : (q11EdgeS000G005082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G005082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G005082F01AtanP1 = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_60e5259c0d20f9a5
  have hBridge2 : q11EdgeS000G005082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082F01AtanDown = N3.frac (2719011835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2719011835 : Int) * (2719011835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7393025358870067225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F01AtanDown ^ 2) = (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) := pow_two q11EdgeS000G005082F01AtanDown
  have hBridge10 : (q11EdgeS000G005082F01AtanDown ^ 2) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7393025358870067225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7393025358870067225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F01AtanP0 * (q11EdgeS000G005082F01AtanDown ^ 2)) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7393025358870067225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7393025358870067225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F01AtanP0 * (q11EdgeS000G005082F01AtanDown ^ 2)) = q11EdgeS000G005082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F01AtanDown ^ 2) 0 q11EdgeS000G005082F01AtanP0 q11EdgeS000G005082F01AtanP1 q11EdgeS000G005082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_243b7539303ef16e : q11EdgeS000G005082F01AtanP2 = N3.frac (54656823956895886279936400076019200625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G005082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F01AtanP2_exact : (q11EdgeS000G005082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G005082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G005082F01AtanP2 = N3.frac (54656823956895886279936400076019200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_243b7539303ef16e
  have hBridge2 : q11EdgeS000G005082F01AtanP1 = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_60e5259c0d20f9a5
  have hBridge3 : q11EdgeS000G005082F01AtanDown = N3.frac (2719011835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2719011835 : Int) * (2719011835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7393025358870067225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F01AtanDown ^ 2) = (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) := pow_two q11EdgeS000G005082F01AtanDown
  have hBridge10 : (q11EdgeS000G005082F01AtanDown ^ 2) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7393025358870067225 : Int) * (7393025358870067225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (54656823956895886279936400076019200625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F01AtanP1 * (q11EdgeS000G005082F01AtanDown ^ 2)) = N3.frac (54656823956895886279936400076019200625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54656823956895886279936400076019200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (54656823956895886279936400076019200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F01AtanP1 * (q11EdgeS000G005082F01AtanDown ^ 2)) = q11EdgeS000G005082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F01AtanDown ^ 2) 1 q11EdgeS000G005082F01AtanP1 q11EdgeS000G005082F01AtanP2 q11EdgeS000G005082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d046da421cda802d : q11EdgeS000G005082F01AtanP3 = N3.frac (404079285548628297380944015778742914706146263684512015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G005082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F01AtanP3_exact : (q11EdgeS000G005082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G005082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G005082F01AtanP3 = N3.frac (404079285548628297380944015778742914706146263684512015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d046da421cda802d
  have hBridge2 : q11EdgeS000G005082F01AtanP2 = N3.frac (54656823956895886279936400076019200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_243b7539303ef16e
  have hBridge3 : q11EdgeS000G005082F01AtanDown = N3.frac (2719011835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2719011835 : Int) * (2719011835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7393025358870067225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F01AtanDown ^ 2) = (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) := pow_two q11EdgeS000G005082F01AtanDown
  have hBridge10 : (q11EdgeS000G005082F01AtanDown ^ 2) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54656823956895886279936400076019200625 : Int) * (7393025358870067225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (404079285548628297380944015778742914706146263684512015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F01AtanP2 * (q11EdgeS000G005082F01AtanDown ^ 2)) = N3.frac (404079285548628297380944015778742914706146263684512015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (404079285548628297380944015778742914706146263684512015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (404079285548628297380944015778742914706146263684512015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F01AtanP2 * (q11EdgeS000G005082F01AtanDown ^ 2)) = q11EdgeS000G005082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F01AtanDown ^ 2) 2 q11EdgeS000G005082F01AtanP2 q11EdgeS000G005082F01AtanP3 q11EdgeS000G005082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b1e9a9df285a315e : q11EdgeS000G005082F01AtanP4 = N3.frac (2987368405055108087310961719889311213474337507663340213459418863664000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G005082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F01AtanP4_exact : (q11EdgeS000G005082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G005082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G005082F01AtanP4 = N3.frac (2987368405055108087310961719889311213474337507663340213459418863664000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b1e9a9df285a315e
  have hBridge2 : q11EdgeS000G005082F01AtanP3 = N3.frac (404079285548628297380944015778742914706146263684512015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d046da421cda802d
  have hBridge3 : q11EdgeS000G005082F01AtanDown = N3.frac (2719011835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2719011835 : Int) * (2719011835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7393025358870067225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F01AtanDown ^ 2) = (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) := pow_two q11EdgeS000G005082F01AtanDown
  have hBridge10 : (q11EdgeS000G005082F01AtanDown ^ 2) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (404079285548628297380944015778742914706146263684512015625 : Int) * (7393025358870067225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2987368405055108087310961719889311213474337507663340213459418863664000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F01AtanP3 * (q11EdgeS000G005082F01AtanDown ^ 2)) = N3.frac (2987368405055108087310961719889311213474337507663340213459418863664000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2987368405055108087310961719889311213474337507663340213459418863664000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2987368405055108087310961719889311213474337507663340213459418863664000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F01AtanP3 * (q11EdgeS000G005082F01AtanDown ^ 2)) = q11EdgeS000G005082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F01AtanDown ^ 2) 3 q11EdgeS000G005082F01AtanP3 q11EdgeS000G005082F01AtanP4 q11EdgeS000G005082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b654f74a57ad7627 : q11EdgeS000G005082F01AtanP5 = N3.frac (22085690374859640815159791892110676930074848791074592969092675216767043900433320621020009765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G005082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F01AtanP5_exact : (q11EdgeS000G005082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G005082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G005082F01AtanP5 = N3.frac (22085690374859640815159791892110676930074848791074592969092675216767043900433320621020009765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b654f74a57ad7627
  have hBridge2 : q11EdgeS000G005082F01AtanP4 = N3.frac (2987368405055108087310961719889311213474337507663340213459418863664000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b1e9a9df285a315e
  have hBridge3 : q11EdgeS000G005082F01AtanDown = N3.frac (2719011835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2719011835 : Int) * (2719011835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7393025358870067225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F01AtanDown ^ 2) = (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) := pow_two q11EdgeS000G005082F01AtanDown
  have hBridge10 : (q11EdgeS000G005082F01AtanDown ^ 2) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2987368405055108087310961719889311213474337507663340213459418863664000390625 : Int) * (7393025358870067225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (22085690374859640815159791892110676930074848791074592969092675216767043900433320621020009765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F01AtanP4 * (q11EdgeS000G005082F01AtanDown ^ 2)) = N3.frac (22085690374859640815159791892110676930074848791074592969092675216767043900433320621020009765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22085690374859640815159791892110676930074848791074592969092675216767043900433320621020009765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (22085690374859640815159791892110676930074848791074592969092675216767043900433320621020009765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F01AtanP4 * (q11EdgeS000G005082F01AtanDown ^ 2)) = q11EdgeS000G005082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F01AtanDown ^ 2) 4 q11EdgeS000G005082F01AtanP4 q11EdgeS000G005082F01AtanP5 q11EdgeS000G005082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_df464f054f1a42fe : q11EdgeS000G005082F01AtanP6 = N3.frac (163280069009489885573911469728919852749735186019851852619975534002239877028281541897248435592939418285000244140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G005082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F01AtanP6_exact : (q11EdgeS000G005082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G005082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G005082F01AtanP6 = N3.frac (163280069009489885573911469728919852749735186019851852619975534002239877028281541897248435592939418285000244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_df464f054f1a42fe
  have hBridge2 : q11EdgeS000G005082F01AtanP5 = N3.frac (22085690374859640815159791892110676930074848791074592969092675216767043900433320621020009765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b654f74a57ad7627
  have hBridge3 : q11EdgeS000G005082F01AtanDown = N3.frac (2719011835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2719011835 : Int) * (2719011835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7393025358870067225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F01AtanDown ^ 2) = (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanDown) := pow_two q11EdgeS000G005082F01AtanDown
  have hBridge10 : (q11EdgeS000G005082F01AtanDown ^ 2) = N3.frac (7393025358870067225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22085690374859640815159791892110676930074848791074592969092675216767043900433320621020009765625 : Int) * (7393025358870067225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (163280069009489885573911469728919852749735186019851852619975534002239877028281541897248435592939418285000244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F01AtanP5 * (q11EdgeS000G005082F01AtanDown ^ 2)) = N3.frac (163280069009489885573911469728919852749735186019851852619975534002239877028281541897248435592939418285000244140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163280069009489885573911469728919852749735186019851852619975534002239877028281541897248435592939418285000244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (163280069009489885573911469728919852749735186019851852619975534002239877028281541897248435592939418285000244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F01AtanP5 * (q11EdgeS000G005082F01AtanDown ^ 2)) = q11EdgeS000G005082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F01AtanDown ^ 2) 5 q11EdgeS000G005082F01AtanP5 q11EdgeS000G005082F01AtanP6 q11EdgeS000G005082F01AtanP5_exact hBridge19
def q11EdgeS000G005082F01AtanSeries : QI := ⟨((76468878050947481690974847632928029899079519254554568393290825117976379857954712012090321948680126710492941744637535194484912114888010003698176574638133874265 : Rat) / (9009 * 2 ^ 520)), ((76468878079071314380771621645445454671456072700784185990379611371833975587567456817690447879822790866698959208025409121212197418956867151051464337770607538599 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G005082F01AtanShifted : QI := ⟨((76468878050947481690974847632928029899079519254554568393290825117976379857954712012090321948680126710492941744637535194484912114888010003698176574638133874265 : Rat) / (9009 * 2 ^ 520)), ((76468878079071314380771621645445454671456072700784185990379611371833975587567456817690447879822790866698959208025409121212197418956867151051464337770607538599 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G005082F01AtanPositive : QI := ⟨((4624981955189258264856901119443867745406629353704660745500287901933126300291556166015029214148606430824116546610548420288790590499959107989897444274399345379047268522845218057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4624981955191940362563162676003698323455150053605625510699285365426600802074230912343870091898928426806299656558724373595103479739974470230926646519907166631355417722539530999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G005082F01AtanValue : QI := ⟨((1724389819885 : Rat) / 1099511627776), ((1724389819887 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7f0df5efa39accac : q11EdgeS000G005082F01AtanSeries.lo = N3.frac (76468878050947481690974847632928029899079519254554568393290825117976379857954712012090321948680126710492941744637535194484912114888010003698176574638133874265) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77aa8482f340cffc : q11EdgeS000G005082F01AtanSeries.hi = N3.frac (76468878079071314380771621645445454671456072700784185990379611371833975587567456817690447879822790866698959208025409121212197418956867151051464337770607538599) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F01AtanSeries_exact : atser q11EdgeS000G005082F01AtanRatio = q11EdgeS000G005082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G005082F01AtanRatio q11EdgeS000G005082F01AtanDown q11EdgeS000G005082F01AtanUp q11EdgeS000G005082F01AtanH0 q11EdgeS000G005082F01AtanP6 q11EdgeS000G005082F01AtanSeries
    q11EdgeS000G005082F01AtanDown_exact q11EdgeS000G005082F01AtanUp_exact q11EdgeS000G005082F01AtanH0_exact q11EdgeS000G005082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F01AtanDown = N3.frac (2719011835) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G005082F01AtanUp = N3.frac (679752959) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G005082F01AtanH0 = N3.frac (1789495517712751668264130841822864374307458909827709252155818757696307131460624344384617673328098397343609749693077155601593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e31c239e38ec02d0
  have hBridge7 : q11EdgeS000G005082F01AtanP6 = N3.frac (163280069009489885573911469728919852749735186019851852619975534002239877028281541897248435592939418285000244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_df464f054f1a42fe
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (2719011835 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2719011835 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G005082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (2719011835 : Int) * (1789495517712751668264130841822864374307458909827709252155818757696307131460624344384617673328098397343609749693077155601593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (4865659491340423916426165664904881207341850704597739267550670466291256426236338428870891245729263380421807471036864403648867911853155 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanH0) = N3.frac (4865659491340423916426165664904881207341850704597739267550670466291256426236338428870891245729263380421807471036864403648867911853155) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2719011835 : Int) * (163280069009489885573911469728919852749735186019851852619975534002239877028281541897248435592939418285000244140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (443960440056419726188261053435177321392987263903903732220389234362535142148842142130666850312437520754931066796248779296875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanP6) = N3.frac (443960440056419726188261053435177321392987263903903732220389234362535142148842142130666850312437520754931066796248779296875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (443960440056419726188261053435177321392987263903903732220389234362535142148842142130666850312437520754931066796248779296875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (443960440056419726188261053435177321392987263903903732220389234362535142148842142130666850312437520754931066796248779296875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanP6) / (13 : Rat)) = N3.frac (443960440056419726188261053435177321392987263903903732220389234362535142148842142130666850312437520754931066796248779296875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((4865659491340423916426165664904881207341850704597739267550670466291256426236338428870891245729263380421807471036864403648867911853155 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (443960440056419726188261053435177321392987263903903732220389234362535142148842142130666850312437520754931066796248779296875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (76468878050947481690974847632928029899079519254554568393290825117976379857954712012090321948680126710492941744637535194484912114888010003698176574638133874265 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanH0) - ((q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanP6) / (13 : Rat))) = N3.frac (76468878050947481690974847632928029899079519254554568393290825117976379857954712012090321948680126710492941744637535194484912114888010003698176574638133874265) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((4865659491340423916426165664904881207341850704597739267550670466291256426236338428870891245729263380421807471036864403648867911853155 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (443960440056419726188261053435177321392987263903903732220389234362535142148842142130666850312437520754931066796248779296875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (76468878050947481690974847632928645228249437452295065323110886273743830538302482822663179408158953184199960039846528298739445153291776338156756175446239343015 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanH0) + ((q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanP6) / (13 : Rat))) = N3.frac (76468878050947481690974847632928645228249437452295065323110886273743830538302482822663179408158953184199960039846528298739445153291776338156756175446239343015) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((679752959 : Int) * 1099511627776 - (2719011835 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G005082F01AtanUp - q11EdgeS000G005082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((76468878050947481690974847632928645228249437452295065323110886273743830538302482822663179408158953184199960039846528298739445153291776338156756175446239343015 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (76468878079071314380771621645445454671456072700784185990379611371833975587567456817690447879822790866698959208025409121212197418956867151051464337770607538599 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanH0) + ((q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G005082F01AtanUp - q11EdgeS000G005082F01AtanDown)) = N3.frac (76468878079071314380771621645445454671456072700784185990379611371833975587567456817690447879822790866698959208025409121212197418956867151051464337770607538599) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G005082F01AtanSeries.lo = N3.frac (76468878050947481690974847632928029899079519254554568393290825117976379857954712012090321948680126710492941744637535194484912114888010003698176574638133874265) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f0df5efa39accac
  have hBridge52 : q11EdgeS000G005082F01AtanSeries.hi = N3.frac (76468878079071314380771621645445454671456072700784185990379611371833975587567456817690447879822790866698959208025409121212197418956867151051464337770607538599) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77aa8482f340cffc
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (76468878050947481690974847632928029899079519254554568393290825117976379857954712012090321948680126710492941744637535194484912114888010003698176574638133874265 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (76468878050947481690974847632928029899079519254554568393290825117976379857954712012090321948680126710492941744637535194484912114888010003698176574638133874265 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanH0) - ((q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanP6) / (13 : Rat))) = q11EdgeS000G005082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (76468878079071314380771621645445454671456072700784185990379611371833975587567456817690447879822790866698959208025409121212197418956867151051464337770607538599 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (76468878079071314380771621645445454671456072700784185990379611371833975587567456817690447879822790866698959208025409121212197418956867151051464337770607538599 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanH0) + ((q11EdgeS000G005082F01AtanDown * q11EdgeS000G005082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G005082F01AtanUp - q11EdgeS000G005082F01AtanDown)) = q11EdgeS000G005082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6ff9309cf3b44a21 : q11EdgeS000G005082F01AtanShifted.lo = N3.frac (76468878050947481690974847632928029899079519254554568393290825117976379857954712012090321948680126710492941744637535194484912114888010003698176574638133874265) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_851302d0c4ef8cae : q11EdgeS000G005082F01AtanShifted.hi = N3.frac (76468878079071314380771621645445454671456072700784185990379611371833975587567456817690447879822790866698959208025409121212197418956867151051464337770607538599) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F01AtanShifted_exact : atanS q11EdgeS000G005082F01AtanReduced = q11EdgeS000G005082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G005082F01AtanReduced q11EdgeS000G005082F01AtanRatio q11EdgeS000G005082F01AtanIndex q11EdgeS000G005082F01AtanSeries q11EdgeS000G005082F01AtanShifted
    q11EdgeS000G005082F01AtanIndex_exact q11EdgeS000G005082F01AtanRatio_exact q11EdgeS000G005082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F01AtanSeries.lo = N3.frac (76468878050947481690974847632928029899079519254554568393290825117976379857954712012090321948680126710492941744637535194484912114888010003698176574638133874265) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f0df5efa39accac
  have hBridge5 : q11EdgeS000G005082F01AtanSeries.hi = N3.frac (76468878079071314380771621645445454671456072700784185990379611371833975587567456817690447879822790866698959208025409121212197418956867151051464337770607538599) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77aa8482f340cffc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (76468878050947481690974847632928029899079519254554568393290825117976379857954712012090321948680126710492941744637535194484912114888010003698176574638133874265 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (76468878050947481690974847632928029899079519254554568393290825117976379857954712012090321948680126710492941744637535194484912114888010003698176574638133874265 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G005082F01AtanSeries.lo) = N3.frac (76468878050947481690974847632928029899079519254554568393290825117976379857954712012090321948680126710492941744637535194484912114888010003698176574638133874265) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (76468878079071314380771621645445454671456072700784185990379611371833975587567456817690447879822790866698959208025409121212197418956867151051464337770607538599 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (76468878079071314380771621645445454671456072700784185990379611371833975587567456817690447879822790866698959208025409121212197418956867151051464337770607538599 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G005082F01AtanSeries.hi) = N3.frac (76468878079071314380771621645445454671456072700784185990379611371833975587567456817690447879822790866698959208025409121212197418956867151051464337770607538599) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G005082F01AtanShifted.lo = N3.frac (76468878050947481690974847632928029899079519254554568393290825117976379857954712012090321948680126710492941744637535194484912114888010003698176574638133874265) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ff9309cf3b44a21
  have hBridge17 : q11EdgeS000G005082F01AtanShifted.hi = N3.frac (76468878079071314380771621645445454671456072700784185990379611371833975587567456817690447879822790866698959208025409121212197418956867151051464337770607538599) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_851302d0c4ef8cae
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (76468878050947481690974847632928029899079519254554568393290825117976379857954712012090321948680126710492941744637535194484912114888010003698176574638133874265 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (76468878050947481690974847632928029899079519254554568393290825117976379857954712012090321948680126710492941744637535194484912114888010003698176574638133874265 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G005082F01AtanSeries.lo) = q11EdgeS000G005082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (76468878079071314380771621645445454671456072700784185990379611371833975587567456817690447879822790866698959208025409121212197418956867151051464337770607538599 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (76468878079071314380771621645445454671456072700784185990379611371833975587567456817690447879822790866698959208025409121212197418956867151051464337770607538599 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G005082F01AtanSeries.hi) = q11EdgeS000G005082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G005082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cfefa64e07397ee6 : q11EdgeS000G005082F01AtanPositive.lo = N3.frac (4624981955189258264856901119443867745406629353704660745500287901933126300291556166015029214148606430824116546610548420288790590499959107989897444274399345379047268522845218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ad1d4d20152928c : q11EdgeS000G005082F01AtanPositive.hi = N3.frac (4624981955191940362563162676003698323455150053605625510699285365426600802074230912343870091898928426806299656558724373595103479739974470230926646519907166631355417722539530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F01AtanPositive_exact : atanP q11EdgeS000G005082F01AtanMagnitude = q11EdgeS000G005082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G005082F01AtanMagnitude q11EdgeS000G005082F01AtanReduced q11EdgeS000G005082F01AtanShifted q11EdgeS000G005082F01AtanPositive
    q11EdgeS000G005082F01AtanReduced_exact q11EdgeS000G005082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F01AtanMagnitude = N3.frac (305189376591720215269) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (1 : Int) * 754711006250000000 < (305189376591720215269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304434665585470215268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G005082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G005082F01AtanShifted.lo = N3.frac (76468878050947481690974847632928029899079519254554568393290825117976379857954712012090321948680126710492941744637535194484912114888010003698176574638133874265) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ff9309cf3b44a21
  have hBridge24 : q11EdgeS000G005082F01AtanShifted.hi = N3.frac (76468878079071314380771621645445454671456072700784185990379611371833975587567456817690447879822790866698959208025409121212197418956867151051464337770607538599) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_851302d0c4ef8cae
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (76468878079071314380771621645445454671456072700784185990379611371833975587567456817690447879822790866698959208025409121212197418956867151051464337770607538599 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4624981955189258264856901119443867745406629353704660745500287901933126300291556166015029214148606430824116546610548420288790590499959107989897444274399345379047268522845218057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082F01AtanShifted.hi) = N3.frac (4624981955189258264856901119443867745406629353704660745500287901933126300291556166015029214148606430824116546610548420288790590499959107989897444274399345379047268522845218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (76468878050947481690974847632928029899079519254554568393290825117976379857954712012090321948680126710492941744637535194484912114888010003698176574638133874265 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4624981955191940362563162676003698323455150053605625510699285365426600802074230912343870091898928426806299656558724373595103479739974470230926646519907166631355417722539530999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082F01AtanShifted.lo) = N3.frac (4624981955191940362563162676003698323455150053605625510699285365426600802074230912343870091898928426806299656558724373595103479739974470230926646519907166631355417722539530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G005082F01AtanPositive.lo = N3.frac (4624981955189258264856901119443867745406629353704660745500287901933126300291556166015029214148606430824116546610548420288790590499959107989897444274399345379047268522845218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfefa64e07397ee6
  have hBridge46 : q11EdgeS000G005082F01AtanPositive.hi = N3.frac (4624981955191940362563162676003698323455150053605625510699285365426600802074230912343870091898928426806299656558724373595103479739974470230926646519907166631355417722539530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ad1d4d20152928c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4624981955189258264856901119443867745406629353704660745500287901933126300291556166015029214148606430824116546610548420288790590499959107989897444274399345379047268522845218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4624981955189258264856901119443867745406629353704660745500287901933126300291556166015029214148606430824116546610548420288790590499959107989897444274399345379047268522845218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082F01AtanShifted.hi) = q11EdgeS000G005082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4624981955191940362563162676003698323455150053605625510699285365426600802074230912343870091898928426806299656558724373595103479739974470230926646519907166631355417722539530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4624981955191940362563162676003698323455150053605625510699285365426600802074230912343870091898928426806299656558724373595103479739974470230926646519907166631355417722539530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082F01AtanShifted.lo) = q11EdgeS000G005082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G005082F01AtanValue_exact : atanI q11EdgeS000G005082F01AtanArgument = q11EdgeS000G005082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G005082F01AtanArgument q11EdgeS000G005082F01AtanMagnitude q11EdgeS000G005082F01AtanPositive q11EdgeS000G005082F01AtanValue
    q11EdgeS000G005082F01AtanMagnitude_exact q11EdgeS000G005082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F01AtanArgument = N3.frac (305189376591720215269) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (0 : Int) * 754711006250000000 ≤ (305189376591720215269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305189376591720215269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G005082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082F01AtanPositive.lo = N3.frac (4624981955189258264856901119443867745406629353704660745500287901933126300291556166015029214148606430824116546610548420288790590499959107989897444274399345379047268522845218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfefa64e07397ee6
  have hBridge10 : q11EdgeS000G005082F01AtanPositive.hi = N3.frac (4624981955191940362563162676003698323455150053605625510699285365426600802074230912343870091898928426806299656558724373595103479739974470230926646519907166631355417722539530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ad1d4d20152928c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1724389819885 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4624981955189258264856901119443867745406629353704660745500287901933126300291556166015029214148606430824116546610548420288790590499959107989897444274399345379047268522845218057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1130629862049941911112123112066468396519713349079368107687461584466882628189782798087369603892452509598798453610874736337451503687083967927756250305914353600112748749737951232 rfl
  have hInt13 : (4624981955189258264856901119443867745406629353704660745500287901933126300291556166015029214148606430824116546610548420288790590499959107989897444274399345379047268522845218057 : Int) * 1099511627776 < ((1724389819885 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1818367736603692299582759485805515679712259470200828961158035609050924308991188508406968422283954545578435360119644131634752322735104182673987420199354484799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G005082F01AtanPositive.lo) = N3.frac (1724389819885) 1099511627776 := root129_rdn_cert (1724389819885 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1724389819887 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4624981955191940362563162676003698323455150053605625510699285365426600802074230912343870091898928426806299656558724373595103479739974470230926646519907166631355417722539530999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1130629878262227661128050119102492577228311506570508687847249399968399822200525162138190288223528567634486061765009853424134170145201231835031508665225438905878453218101428223 rfl
  have hInt17 : (4624981955191940362563162676003698323455150053605625510699285365426600802074230912343870091898928426806299656558724373595103479739974470230926646519907166631355417722539530999 : Int) * 1099511627776 ≤ (1724389819887 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1818367720391406549566832478769491499003661312709688380998247793549407114980446144356147737952878487542747751965509014548069656276986918766712161840043399494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G005082F01AtanPositive.hi) = N3.frac (1724389819887) 1099511627776 := root129_rup_cert (1724389819887 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G005082F01AtanValue.lo = N3.frac (1724389819885) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G005082F01AtanValue.hi = N3.frac (1724389819887) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724389819885 : Int) * 1099511627776 = (1724389819885 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G005082F01AtanPositive.lo) = q11EdgeS000G005082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724389819887 : Int) * 1099511627776 = (1724389819887 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G005082F01AtanPositive.hi) = q11EdgeS000G005082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G005082F01 : EV := ⟨⟨((1574087470003 : Rat) / 1099511627776), ((196760933751 : Rat) / 137438953472)⟩, ⟨((2996405899663 : Rat) / 2199023255552), ((2996405899665 : Rat) / 2199023255552)⟩, ⟨((1724389819885 : Rat) / 1099511627776), ((1724389819887 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G005082F01AtU_exact : edge q11EdgeS000G005082F01U q11EdgeS000G005082Y = q11EdgeS000G005082F01 := by
  refine q11Edge082_exact q11EdgeS000G005082F01U q11EdgeS000G005082Y q11EdgeS000G005082F01LogArgument q11EdgeS000G005082F01AtanArgument q11EdgeS000G005082F01LogValue q11EdgeS000G005082F01AtanValue q11EdgeS000G005082F01
    q11EdgeS000G005082F01LogArgument_exact q11EdgeS000G005082F01AtanArgument_exact q11EdgeS000G005082F01LogValue_exact q11EdgeS000G005082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F01U = N3.frac (305189376591720215269) (78126390273907405000) := rfl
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
  have hInt18 : (0 : Int) * 78126390273907405000 ≤ (305189376591720215269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305189376591720215269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G005082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15625278054781481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15625278054781480 rfl
  have hInt22 : (0 : Int) * 15625278054781481 ≤ (150942201250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150942201250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G005082F01LogValue.lo = N3.frac (2996405899663) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G005082F01LogValue.hi = N3.frac (2996405899665) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2996405899663 : Int) * (2199023255552 : Int) = (2996405899663 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F01LogValue.lo) = N3.frac (2996405899663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2996405899665 : Int) * (2199023255552 : Int) = (2996405899665 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F01LogValue.hi) = N3.frac (2996405899665) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G005082F01AtanValue.lo = N3.frac (1724389819885) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G005082F01AtanValue.hi = N3.frac (1724389819887) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2996405899663 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797382644111 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F01LogValue.lo) - (1 : Rat)) = N3.frac (797382644111) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (305189376591720215269 : Int) * (797382644111 : Int) * (171801749084653970742900162560000 : Int) = (243352712061293594561125335130859 : Int) * 78126390273907405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F01LogValue.lo) - (1 : Rat))) = N3.frac (243352712061293594561125335130859) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (150942201250000 : Int) * (1724389819885 : Int) * (1073760931779087317143126016 : Int) = (16267699701658307616015625 : Int) * 15625278054781481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G005082Y * q11EdgeS000G005082F01AtanValue.lo) = N3.frac (16267699701658307616015625) (1073760931779087317143126016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((243352712061293594561125335130859 : Int) * 1073760931779087317143126016 + (16267699701658307616015625 : Int) * 171801749084653970742900162560000) * (171801749084653970742900162560000 : Int) = (245955544013558923779687835130859 : Int) * 171801749084653970742900162560000 * 1073760931779087317143126016 := rfl
  have hBridge57 : ((q11EdgeS000G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F01AtanValue.lo)) = N3.frac (245955544013558923779687835130859) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2996405899665 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797382644113 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F01LogValue.hi) - (1 : Rat)) = N3.frac (797382644113) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (305189376591720215269 : Int) * (797382644113 : Int) * (171801749084653970742900162560000 : Int) = (243352712061903973314308775561397 : Int) * 78126390273907405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F01LogValue.hi) - (1 : Rat))) = N3.frac (243352712061903973314308775561397) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (150942201250000 : Int) * (1724389819887 : Int) * (1073760931779087317143126016 : Int) = (16267699701677175391171875 : Int) * 15625278054781481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G005082Y * q11EdgeS000G005082F01AtanValue.hi) = N3.frac (16267699701677175391171875) (1073760931779087317143126016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((243352712061903973314308775561397 : Int) * 1073760931779087317143126016 + (16267699701677175391171875 : Int) * 171801749084653970742900162560000) * (171801749084653970742900162560000 : Int) = (245955544014172321376896275561397 : Int) * 171801749084653970742900162560000 * 1073760931779087317143126016 := rfl
  have hBridge77 : ((q11EdgeS000G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F01AtanValue.hi)) = N3.frac (245955544014172321376896275561397) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171801749084653970742900162560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1574087470003 : Int) * 171801749084653970742900162560000 ≤ (245955544013558923779687835130859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126594620495586750988473371459584 rfl
  have hInt80 : (245955544013558923779687835130859 : Int) * 1099511627776 < ((1574087470003 : Int)+1) * 171801749084653970742900162560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45207128589067219754426791100415 rfl
  have hBridge81 : (rdn ((q11EdgeS000G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F01AtanValue.lo))) = N3.frac (1574087470003) 1099511627776 := root129_rdn_cert (1574087470003 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171801749084653970742900162560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1574087470008 : Int)-1) * 171801749084653970742900162560000 < (245955544014172321376896275561397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113825414737510399364039360643071 rfl
  have hInt84 : (245955544014172321376896275561397 : Int) * 1099511627776 ≤ (1574087470008 : Int) * 171801749084653970742900162560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57976334347143571378860801916928 rfl
  have hBridge85 : (rup ((q11EdgeS000G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F01AtanValue.hi))) = N3.frac (1574087470008) 1099511627776 := root129_rup_cert (1574087470008 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G005082F01.g.lo = N3.frac (1574087470003) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1574087470003 : Int) * 1099511627776 = (1574087470003 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F01AtanValue.lo))) = q11EdgeS000G005082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G005082F01.g.hi = N3.frac (196760933751) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1574087470008 : Int) * 137438953472 = (196760933751 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F01AtanValue.hi))) = q11EdgeS000G005082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G005082F01.l.lo = N3.frac (2996405899663) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2996405899663 : Int) * 2199023255552 = (2996405899663 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F01LogValue.lo) = q11EdgeS000G005082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G005082F01.l.hi = N3.frac (2996405899665) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2996405899665 : Int) * 2199023255552 = (2996405899665 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F01LogValue.hi) = q11EdgeS000G005082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G005082F01.a.lo = N3.frac (1724389819885) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1724389819885 : Int) * 1099511627776 = (1724389819885 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G005082F01AtanValue.lo = q11EdgeS000G005082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G005082F01.a.hi = N3.frac (1724389819887) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1724389819887 : Int) * 1099511627776 = (1724389819887 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G005082F01AtanValue.hi = q11EdgeS000G005082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G005082F01_exact : edge (q11EdgeS000G005082X + frequencyEdge 1) q11EdgeS000G005082Y = q11EdgeS000G005082F01 := by
  rw [q11EdgeS000G005082F01U_exact]
  exact q11EdgeS000G005082F01AtU_exact

end Li2Lean.P0.Q11Data
end
