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
def q11EdgeS000G005082F02U : Rat := ((383315766865627620269 : Rat) / 78126390273907405000)
def q11EdgeS000G005082F02LogArgument : Rat := ((146931546716487140305187961580572059632361 : Rat) / 6103732857230893568861166513834025000000)
def q11EdgeS000G005082F02AtanArgument : Rat := ((383315766865627620269 : Rat) / 754711006250000000)
theorem q11EdgeS000G005082F02U_exact : q11EdgeS000G005082X + frequencyEdge 2 = q11EdgeS000G005082F02U := by
  have hBridge1 : q11EdgeS000G005082X = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187999791180859107769 : Int) * 2 + (5 : Int) * 78126390273907405000) * (78126390273907405000 : Int) = (383315766865627620269 : Int) * 78126390273907405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G005082X + frequencyEdge 2) = N3.frac (383315766865627620269) (78126390273907405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G005082F02U = N3.frac (383315766865627620269) (78126390273907405000) := rfl
  have hInt9 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (383315766865627620269 : Int) * 78126390273907405000 = (383315766865627620269 : Int) * 78126390273907405000 := rfl
  have hBridge12 : (q11EdgeS000G005082X + frequencyEdge 2) = q11EdgeS000G005082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G005082F02LogArgument_exact : q11EdgeS000G005082F02U ^ 2 + q11EdgeS000G005082Y ^ 2 = q11EdgeS000G005082F02LogArgument := by
  have hBridge1 : q11EdgeS000G005082F02U = N3.frac (383315766865627620269) (78126390273907405000) := rfl
  have hInt2 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (383315766865627620269 : Int) * (383315766865627620269 : Int) * (6103732857230893568861166513834025000000 : Int) = (146930977127784185417648899080572059632361 : Int) * 78126390273907405000 * 78126390273907405000 := rfl
  have hBridge6 : (q11EdgeS000G005082F02U * q11EdgeS000G005082F02U) = N3.frac (146930977127784185417648899080572059632361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F02U ^ 2) = (q11EdgeS000G005082F02U * q11EdgeS000G005082F02U) := pow_two q11EdgeS000G005082F02U
  have hBridge8 : (q11EdgeS000G005082F02U ^ 2) = N3.frac (146930977127784185417648899080572059632361) (6103732857230893568861166513834025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((146930977127784185417648899080572059632361 : Int) * 244149314289235742754446660553361 + (22783548118195501562500000000 : Int) * 6103732857230893568861166513834025000000) * (6103732857230893568861166513834025000000 : Int) = (146931546716487140305187961580572059632361 : Int) * 6103732857230893568861166513834025000000 * 244149314289235742754446660553361 := rfl
  have hBridge21 : ((q11EdgeS000G005082F02U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = N3.frac (146931546716487140305187961580572059632361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G005082F02LogArgument = N3.frac (146931546716487140305187961580572059632361) (6103732857230893568861166513834025000000) := rfl
  have hInt23 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146931546716487140305187961580572059632361 : Int) * 6103732857230893568861166513834025000000 = (146931546716487140305187961580572059632361 : Int) * 6103732857230893568861166513834025000000 := rfl
  have hBridge26 : ((q11EdgeS000G005082F02U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = q11EdgeS000G005082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G005082F02AtanArgument_exact : q11EdgeS000G005082F02U / q11EdgeS000G005082Y = q11EdgeS000G005082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G005082F02U = N3.frac (383315766865627620269) (78126390273907405000) := rfl
  have hBridge2 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (150942201250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (383315766865627620269 : Int) * 15625278054781481 * (754711006250000000 : Int) = (383315766865627620269 : Int) * 78126390273907405000 * (150942201250000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G005082F02U / q11EdgeS000G005082Y) = N3.frac (383315766865627620269) (754711006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G005082F02AtanArgument = N3.frac (383315766865627620269) (754711006250000000) := rfl
  have hInt10 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (383315766865627620269 : Int) * 754711006250000000 = (383315766865627620269 : Int) * 754711006250000000 := rfl
  have hBridge13 : (q11EdgeS000G005082F02U / q11EdgeS000G005082Y) = q11EdgeS000G005082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G005082F02LogK : Int := 5
def q11EdgeS000G005082F02LogDown : Rat := ((827121635443 : Rat) / 1099511627776)
def q11EdgeS000G005082F02LogUp : Rat := ((206780408861 : Rat) / 274877906944)
def q11EdgeS000G005082F02LogY : Rat := ((-272389992333 : Rat) / 1926633263219)
theorem q11EdgeS000G005082F02LogK_exact : logRed q11EdgeS000G005082F02LogArgument = q11EdgeS000G005082F02LogK := by
  have hBridge1 : q11EdgeS000G005082F02LogArgument = N3.frac (146931546716487140305187961580572059632361) (6103732857230893568861166513834025000000) := rfl
  have hInt2 : (6103732857230893568861166513834025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1151339305225337850133516354930916158759 : Int) * 146931546716487140305187961580572059632361 + (27715509323419467300223109447058410306874 : Int) * 6103732857230893568861166513834025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G005082F02LogArgument.num = (146931546716487140305187961580572059632361 : Int) ∧ q11EdgeS000G005082F02LogArgument.den = (6103732857230893568861166513834025000000 : Nat) := N3.canonical hInt2 (-1151339305225337850133516354930916158759) (27715509323419467300223109447058410306874) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 146931546716487140305187961580572059632361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (146931546716487140305187961580572059632361 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 146931546716487140305187961580572059632361 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (146931546716487140305187961580572059632361 : Int) * 1 * (97659725715694297101778664221344400000000 : Int) = (146931546716487140305187961580572059632361 : Int) * 6103732857230893568861166513834025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G005082F02LogArgument / pow2z (4 : Int)) = N3.frac (146931546716487140305187961580572059632361) (97659725715694297101778664221344400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (97659725715694297101778664221344400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97659725715694297101778664221344399999999 rfl
  have hInt41 : (4 : Int) * 97659725715694297101778664221344400000000 < (146931546716487140305187961580572059632361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50155737286684232508449227856338578897082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G005082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G005082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G005082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 146931546716487140305187961580572059632361 : Int) - (Nat.log2 6103732857230893568861166513834025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G005082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G005082F02LogDown_exact : rdn (q11EdgeS000G005082F02LogArgument / pow2z q11EdgeS000G005082F02LogK) = q11EdgeS000G005082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G005082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G005082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F02LogArgument = N3.frac (146931546716487140305187961580572059632361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195319451431388594203557328442688800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146931546716487140305187961580572059632361 : Int) * 1 * (195319451431388594203557328442688800000000 : Int) = (146931546716487140305187961580572059632361 : Int) * 6103732857230893568861166513834025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F02LogArgument / pow2z q11EdgeS000G005082F02LogK) = N3.frac (146931546716487140305187961580572059632361) (195319451431388594203557328442688800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195319451431388594203557328442688800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827121635443 : Int) * 195319451431388594203557328442688800000000 ≤ (146931546716487140305187961580572059632361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130422271425505505169474511343044836059136 rfl
  have hInt18 : (146931546716487140305187961580572059632361 : Int) * 1099511627776 < ((827121635443 : Int)+1) * 195319451431388594203557328442688800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64897180005883089034082817099643963940863 rfl
  have hBridge19 : (rdn (q11EdgeS000G005082F02LogArgument / pow2z q11EdgeS000G005082F02LogK)) = N3.frac (827121635443) 1099511627776 := root129_rdn_cert (827121635443 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082F02LogDown = N3.frac (827121635443) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827121635443 : Int) * 1099511627776 = (827121635443 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G005082F02LogArgument / pow2z q11EdgeS000G005082F02LogK)) = q11EdgeS000G005082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082F02LogUp_exact : rup (q11EdgeS000G005082F02LogArgument / pow2z q11EdgeS000G005082F02LogK) = q11EdgeS000G005082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G005082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G005082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F02LogArgument = N3.frac (146931546716487140305187961580572059632361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195319451431388594203557328442688800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146931546716487140305187961580572059632361 : Int) * 1 * (195319451431388594203557328442688800000000 : Int) = (146931546716487140305187961580572059632361 : Int) * 6103732857230893568861166513834025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F02LogArgument / pow2z q11EdgeS000G005082F02LogK) = N3.frac (146931546716487140305187961580572059632361) (195319451431388594203557328442688800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195319451431388594203557328442688800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827121635444 : Int)-1) * 195319451431388594203557328442688800000000 < (146931546716487140305187961580572059632361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130422271425505505169474511343044836059135 rfl
  have hInt18 : (146931546716487140305187961580572059632361 : Int) * 1099511627776 ≤ (827121635444 : Int) * 195319451431388594203557328442688800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64897180005883089034082817099643963940864 rfl
  have hBridge19 : (rup (q11EdgeS000G005082F02LogArgument / pow2z q11EdgeS000G005082F02LogK)) = N3.frac (827121635444) 1099511627776 := root129_rup_cert (827121635444 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082F02LogUp = N3.frac (206780408861) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827121635444 : Int) * 274877906944 = (206780408861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G005082F02LogArgument / pow2z q11EdgeS000G005082F02LogK)) = q11EdgeS000G005082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082F02LogY_exact : logCoordinate q11EdgeS000G005082F02LogDown = q11EdgeS000G005082F02LogY := by
  have hBridge1 : q11EdgeS000G005082F02LogDown = N3.frac (827121635443) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((827121635443 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-272389992333 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G005082F02LogDown - (1 : Rat)) = N3.frac (-272389992333) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((827121635443 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1926633263219 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G005082F02LogDown + (1 : Rat)) = N3.frac (1926633263219) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-272389992333 : Int) * 1099511627776 * (1926633263219 : Int) = (-272389992333 : Int) * 1099511627776 * (1926633263219 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G005082F02LogDown - (1 : Rat)) / (q11EdgeS000G005082F02LogDown + (1 : Rat))) = N3.frac (-272389992333) (1926633263219) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G005082F02LogDown = ((q11EdgeS000G005082F02LogDown - (1 : Rat)) / (q11EdgeS000G005082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G005082F02LogDown = N3.frac (-272389992333) (1926633263219) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G005082F02LogY = N3.frac (-272389992333) (1926633263219) := rfl
  have hInt23 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-272389992333 : Int) * 1926633263219 = (-272389992333 : Int) * 1926633263219 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G005082F02LogDown = q11EdgeS000G005082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G005082F02LogH0 : Rat := ((39018652252694413421568845332815407931574750664427169606249604179298512993622863178672607321417722266714786419022751642920756 : Rat) / 38757274631797066207894055532327609614908851066131166520619581405762857553609845696625003773710438002762751024062996686219055)
def q11EdgeS000G005082F02LogH1 : Rat := ((10568354203068827687105968415911121180453263521172903757018427689827956815413891240289025023647303927 : Rat) / 31323939529706783971711810848007071530134623742746664210672995498592661375833246940275199500991037765)
def q11EdgeS000G005082F02LogH2 : Rat := ((570742804037487173040090040089551322840023975160766955527109212154578138016 : Rat) / 2812917623514977229909402299606481995523655551779473411357700008320560267455)
def q11EdgeS000G005082F02LogH3 : Rat := ((21993761045200342188773401809741518374444455282145 : Rat) / 151561502329752727940497931892378383613158392380731)
def q11EdgeS000G005082F02LogH4 : Rat := ((41498839811669364109707572 : Rat) / 367479657363247361285954139)
def q11EdgeS000G005082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082F02LogP1 : Rat := ((74196307923171798782889 : Rat) / 3711915730941892538241961)
def q11EdgeS000G005082F02LogP2 : Rat := ((5505092109430126244721087249880896141759186321 : Rat) / 13778318393613884358227084717488943964832581125521)
def q11EdgeS000G005082F02LogP3 : Rat := ((408457509296701027030181376131744914159949561354212365500282777661369 : Rat) / 51143956791181404180170950901936036282248282759626789297412727424010186681)
def q11EdgeS000G005082F02LogP4 : Rat := ((30306039133309837072560729236837529716989169419554416660303486029942862340514138391993515041 : Rat) / 189842057755798690737647338472770130485664386319676752791957548476319159853534829941061815157521441)
def q11EdgeS000G005082F02LogP5 : Rat := ((2248596211466751258237965795001022973665818424138090783914393207486913935374095488627700122651408963309424714933449 : Rat) / 704677720578128476507164646042320174816524564838748482193083298286597410065633558120454614067462509141140927710236303385801)
def q11EdgeS000G005082F02LogP6 : Rat := ((166837536900864605925010604866693586512418572924542114780529769669939375994231331728317945815394311253431073356706222879944769320834954161 : Rat) / 2615704316258230472785772691320581730546630065943941243100226260979742429968380450690854451281029636380465884543593741345775590935216583256469795761)
theorem q11EdgeS000G005082F02LogH6_exact : hsum (q11EdgeS000G005082F02LogY ^ 2) 6 0 = q11EdgeS000G005082F02LogH6 := by
  have hBridge1 : q11EdgeS000G005082F02LogY = N3.frac (-272389992333) (1926633263219) := rfl
  have hInt2 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272389992333 : Int) * (-272389992333 : Int) * (3711915730941892538241961 : Int) = (74196307923171798782889 : Int) * 1926633263219 * 1926633263219 := rfl
  have hBridge6 : (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) = N3.frac (74196307923171798782889) (3711915730941892538241961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F02LogY ^ 2) = (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) := pow_two q11EdgeS000G005082F02LogY
  have hBridge8 : (q11EdgeS000G005082F02LogY ^ 2) = N3.frac (74196307923171798782889) (3711915730941892538241961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G005082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G005082F02LogH5_exact : hsum (q11EdgeS000G005082F02LogY ^ 2) 5 1 = q11EdgeS000G005082F02LogH5 := by
  have hBridge1 : q11EdgeS000G005082F02LogY = N3.frac (-272389992333) (1926633263219) := rfl
  have hInt2 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272389992333 : Int) * (-272389992333 : Int) * (3711915730941892538241961 : Int) = (74196307923171798782889 : Int) * 1926633263219 * 1926633263219 := rfl
  have hBridge6 : (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) = N3.frac (74196307923171798782889) (3711915730941892538241961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F02LogY ^ 2) = (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) := pow_two q11EdgeS000G005082F02LogY
  have hBridge8 : (q11EdgeS000G005082F02LogY ^ 2) = N3.frac (74196307923171798782889) (3711915730941892538241961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74196307923171798782889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3711915730941892538241961 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G005082F02LogY ^ 2) * q11EdgeS000G005082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082F02LogY ^ 2) * q11EdgeS000G005082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082F02LogY ^ 2) * q11EdgeS000G005082F02LogH6)) = q11EdgeS000G005082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F02LogY ^ 2) 5 0 q11EdgeS000G005082F02LogH6 q11EdgeS000G005082F02LogH5 q11EdgeS000G005082F02LogH6_exact hBridge32
theorem q11EdgeS000G005082F02LogH4_exact : hsum (q11EdgeS000G005082F02LogY ^ 2) 4 2 = q11EdgeS000G005082F02LogH4 := by
  have hBridge1 : q11EdgeS000G005082F02LogY = N3.frac (-272389992333) (1926633263219) := rfl
  have hInt2 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272389992333 : Int) * (-272389992333 : Int) * (3711915730941892538241961 : Int) = (74196307923171798782889 : Int) * 1926633263219 * 1926633263219 := rfl
  have hBridge6 : (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) = N3.frac (74196307923171798782889) (3711915730941892538241961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F02LogY ^ 2) = (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) := pow_two q11EdgeS000G005082F02LogY
  have hBridge8 : (q11EdgeS000G005082F02LogY ^ 2) = N3.frac (74196307923171798782889) (3711915730941892538241961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F02LogH4 = N3.frac (41498839811669364109707572) (367479657363247361285954139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40831073040360817920661571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74196307923171798782889 : Int) * (1 : Int) * (40831073040360817920661571 : Int) = (74196307923171798782889 : Int) * 3711915730941892538241961 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G005082F02LogY ^ 2) * q11EdgeS000G005082F02LogH5) = N3.frac (74196307923171798782889) (40831073040360817920661571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40831073040360817920661571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367479657363247361285954139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40831073040360817920661571 + (74196307923171798782889 : Int) * 9) * (367479657363247361285954139 : Int) = (41498839811669364109707572 : Int) * 9 * 40831073040360817920661571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082F02LogY ^ 2) * q11EdgeS000G005082F02LogH5)) = N3.frac (41498839811669364109707572) (367479657363247361285954139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367479657363247361285954139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367479657363247361285954139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41498839811669364109707572 : Int) * 367479657363247361285954139 = (41498839811669364109707572 : Int) * 367479657363247361285954139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082F02LogY ^ 2) * q11EdgeS000G005082F02LogH5)) = q11EdgeS000G005082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F02LogY ^ 2) 4 1 q11EdgeS000G005082F02LogH5 q11EdgeS000G005082F02LogH4 q11EdgeS000G005082F02LogH5_exact hBridge32
theorem q11EdgeS000G005082F02LogH3_exact : hsum (q11EdgeS000G005082F02LogY ^ 2) 3 3 = q11EdgeS000G005082F02LogH3 := by
  have hBridge1 : q11EdgeS000G005082F02LogY = N3.frac (-272389992333) (1926633263219) := rfl
  have hInt2 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272389992333 : Int) * (-272389992333 : Int) * (3711915730941892538241961 : Int) = (74196307923171798782889 : Int) * 1926633263219 * 1926633263219 := rfl
  have hBridge6 : (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) = N3.frac (74196307923171798782889) (3711915730941892538241961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F02LogY ^ 2) = (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) := pow_two q11EdgeS000G005082F02LogY
  have hBridge8 : (q11EdgeS000G005082F02LogY ^ 2) = N3.frac (74196307923171798782889) (3711915730941892538241961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F02LogH3 = N3.frac (21993761045200342188773401809741518374444455282145) (151561502329752727940497931892378383613158392380731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F02LogH4 = N3.frac (41498839811669364109707572) (367479657363247361285954139) := rfl
  have hInt19 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367479657363247361285954139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151561502329752727940497931892378383613158392380731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74196307923171798782889 : Int) * (41498839811669364109707572 : Int) * (151561502329752727940497931892378383613158392380731 : Int) = (342117855235666768702268682258892143993256370612 : Int) * 3711915730941892538241961 * 367479657363247361285954139 := rfl
  have hBridge23 : ((q11EdgeS000G005082F02LogY ^ 2) * q11EdgeS000G005082F02LogH4) = N3.frac (342117855235666768702268682258892143993256370612) (151561502329752727940497931892378383613158392380731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151561502329752727940497931892378383613158392380731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (151561502329752727940497931892378383613158392380731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 151561502329752727940497931892378383613158392380731 + (342117855235666768702268682258892143993256370612 : Int) * 7) * (151561502329752727940497931892378383613158392380731 : Int) = (21993761045200342188773401809741518374444455282145 : Int) * 7 * 151561502329752727940497931892378383613158392380731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082F02LogY ^ 2) * q11EdgeS000G005082F02LogH4)) = N3.frac (21993761045200342188773401809741518374444455282145) (151561502329752727940497931892378383613158392380731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151561502329752727940497931892378383613158392380731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (151561502329752727940497931892378383613158392380731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21993761045200342188773401809741518374444455282145 : Int) * 151561502329752727940497931892378383613158392380731 = (21993761045200342188773401809741518374444455282145 : Int) * 151561502329752727940497931892378383613158392380731 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082F02LogY ^ 2) * q11EdgeS000G005082F02LogH4)) = q11EdgeS000G005082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F02LogY ^ 2) 3 2 q11EdgeS000G005082F02LogH4 q11EdgeS000G005082F02LogH3 q11EdgeS000G005082F02LogH4_exact hBridge32
theorem q11EdgeS000G005082F02LogH2_exact : hsum (q11EdgeS000G005082F02LogY ^ 2) 2 4 = q11EdgeS000G005082F02LogH2 := by
  have hBridge1 : q11EdgeS000G005082F02LogY = N3.frac (-272389992333) (1926633263219) := rfl
  have hInt2 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272389992333 : Int) * (-272389992333 : Int) * (3711915730941892538241961 : Int) = (74196307923171798782889 : Int) * 1926633263219 * 1926633263219 := rfl
  have hBridge6 : (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) = N3.frac (74196307923171798782889) (3711915730941892538241961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F02LogY ^ 2) = (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) := pow_two q11EdgeS000G005082F02LogY
  have hBridge8 : (q11EdgeS000G005082F02LogY ^ 2) = N3.frac (74196307923171798782889) (3711915730941892538241961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F02LogH2 = N3.frac (570742804037487173040090040089551322840023975160766955527109212154578138016) (2812917623514977229909402299606481995523655551779473411357700008320560267455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F02LogH3 = N3.frac (21993761045200342188773401809741518374444455282145) (151561502329752727940497931892378383613158392380731) := rfl
  have hInt19 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (151561502329752727940497931892378383613158392380731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (562583524702995445981880459921296399104731110355894682271540001664112053491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74196307923171798782889 : Int) * (21993761045200342188773401809741518374444455282145 : Int) * (562583524702995445981880459921296399104731110355894682271540001664112053491 : Int) = (1631855866898345411641916033650984747058572960974454651113842098093216905 : Int) * 3711915730941892538241961 * 151561502329752727940497931892378383613158392380731 := rfl
  have hBridge23 : ((q11EdgeS000G005082F02LogY ^ 2) * q11EdgeS000G005082F02LogH3) = N3.frac (1631855866898345411641916033650984747058572960974454651113842098093216905) (562583524702995445981880459921296399104731110355894682271540001664112053491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (562583524702995445981880459921296399104731110355894682271540001664112053491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2812917623514977229909402299606481995523655551779473411357700008320560267455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 562583524702995445981880459921296399104731110355894682271540001664112053491 + (1631855866898345411641916033650984747058572960974454651113842098093216905 : Int) * 5) * (2812917623514977229909402299606481995523655551779473411357700008320560267455 : Int) = (570742804037487173040090040089551322840023975160766955527109212154578138016 : Int) * 5 * 562583524702995445981880459921296399104731110355894682271540001664112053491 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082F02LogY ^ 2) * q11EdgeS000G005082F02LogH3)) = N3.frac (570742804037487173040090040089551322840023975160766955527109212154578138016) (2812917623514977229909402299606481995523655551779473411357700008320560267455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2812917623514977229909402299606481995523655551779473411357700008320560267455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2812917623514977229909402299606481995523655551779473411357700008320560267455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (570742804037487173040090040089551322840023975160766955527109212154578138016 : Int) * 2812917623514977229909402299606481995523655551779473411357700008320560267455 = (570742804037487173040090040089551322840023975160766955527109212154578138016 : Int) * 2812917623514977229909402299606481995523655551779473411357700008320560267455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082F02LogY ^ 2) * q11EdgeS000G005082F02LogH3)) = q11EdgeS000G005082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F02LogY ^ 2) 2 3 q11EdgeS000G005082F02LogH3 q11EdgeS000G005082F02LogH2 q11EdgeS000G005082F02LogH3_exact hBridge32
theorem q11EdgeS000G005082F02LogH1_exact : hsum (q11EdgeS000G005082F02LogY ^ 2) 1 5 = q11EdgeS000G005082F02LogH1 := by
  have hBridge1 : q11EdgeS000G005082F02LogY = N3.frac (-272389992333) (1926633263219) := rfl
  have hInt2 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272389992333 : Int) * (-272389992333 : Int) * (3711915730941892538241961 : Int) = (74196307923171798782889 : Int) * 1926633263219 * 1926633263219 := rfl
  have hBridge6 : (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) = N3.frac (74196307923171798782889) (3711915730941892538241961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F02LogY ^ 2) = (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) := pow_two q11EdgeS000G005082F02LogY
  have hBridge8 : (q11EdgeS000G005082F02LogY ^ 2) = N3.frac (74196307923171798782889) (3711915730941892538241961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F02LogH1 = N3.frac (10568354203068827687105968415911121180453263521172903757018427689827956815413891240289025023647303927) (31323939529706783971711810848007071530134623742746664210672995498592661375833246940275199500991037765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F02LogH2 = N3.frac (570742804037487173040090040089551322840023975160766955527109212154578138016) (2812917623514977229909402299606481995523655551779473411357700008320560267455) := rfl
  have hInt19 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2812917623514977229909402299606481995523655551779473411357700008320560267455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10441313176568927990570603616002357176711541247582221403557665166197553791944415646758399833663679255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74196307923171798782889 : Int) * (570742804037487173040090040089551322840023975160766955527109212154578138016 : Int) * (10441313176568927990570603616002357176711541247582221403557665166197553791944415646758399833663679255 : Int) = (42347008833299898845121599969588001247240757863560784486920841210134341156491864510208396661208224 : Int) * 3711915730941892538241961 * 2812917623514977229909402299606481995523655551779473411357700008320560267455 := rfl
  have hBridge23 : ((q11EdgeS000G005082F02LogY ^ 2) * q11EdgeS000G005082F02LogH2) = N3.frac (42347008833299898845121599969588001247240757863560784486920841210134341156491864510208396661208224) (10441313176568927990570603616002357176711541247582221403557665166197553791944415646758399833663679255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10441313176568927990570603616002357176711541247582221403557665166197553791944415646758399833663679255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31323939529706783971711810848007071530134623742746664210672995498592661375833246940275199500991037765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10441313176568927990570603616002357176711541247582221403557665166197553791944415646758399833663679255 + (42347008833299898845121599969588001247240757863560784486920841210134341156491864510208396661208224 : Int) * 3) * (31323939529706783971711810848007071530134623742746664210672995498592661375833246940275199500991037765 : Int) = (10568354203068827687105968415911121180453263521172903757018427689827956815413891240289025023647303927 : Int) * 3 * 10441313176568927990570603616002357176711541247582221403557665166197553791944415646758399833663679255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082F02LogY ^ 2) * q11EdgeS000G005082F02LogH2)) = N3.frac (10568354203068827687105968415911121180453263521172903757018427689827956815413891240289025023647303927) (31323939529706783971711810848007071530134623742746664210672995498592661375833246940275199500991037765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31323939529706783971711810848007071530134623742746664210672995498592661375833246940275199500991037765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31323939529706783971711810848007071530134623742746664210672995498592661375833246940275199500991037765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10568354203068827687105968415911121180453263521172903757018427689827956815413891240289025023647303927 : Int) * 31323939529706783971711810848007071530134623742746664210672995498592661375833246940275199500991037765 = (10568354203068827687105968415911121180453263521172903757018427689827956815413891240289025023647303927 : Int) * 31323939529706783971711810848007071530134623742746664210672995498592661375833246940275199500991037765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082F02LogY ^ 2) * q11EdgeS000G005082F02LogH2)) = q11EdgeS000G005082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F02LogY ^ 2) 1 4 q11EdgeS000G005082F02LogH2 q11EdgeS000G005082F02LogH1 q11EdgeS000G005082F02LogH2_exact hBridge32
theorem q11EdgeS000G005082F02LogH0_exact : hsum (q11EdgeS000G005082F02LogY ^ 2) 0 6 = q11EdgeS000G005082F02LogH0 := by
  have hBridge1 : q11EdgeS000G005082F02LogY = N3.frac (-272389992333) (1926633263219) := rfl
  have hInt2 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272389992333 : Int) * (-272389992333 : Int) * (3711915730941892538241961 : Int) = (74196307923171798782889 : Int) * 1926633263219 * 1926633263219 := rfl
  have hBridge6 : (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) = N3.frac (74196307923171798782889) (3711915730941892538241961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F02LogY ^ 2) = (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) := pow_two q11EdgeS000G005082F02LogY
  have hBridge8 : (q11EdgeS000G005082F02LogY ^ 2) = N3.frac (74196307923171798782889) (3711915730941892538241961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F02LogH0 = N3.frac (39018652252694413421568845332815407931574750664427169606249604179298512993622863178672607321417722266714786419022751642920756) (38757274631797066207894055532327609614908851066131166520619581405762857553609845696625003773710438002762751024062996686219055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F02LogH1 = N3.frac (10568354203068827687105968415911121180453263521172903757018427689827956815413891240289025023647303927) (31323939529706783971711810848007071530134623742746664210672995498592661375833246940275199500991037765) := rfl
  have hInt19 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31323939529706783971711810848007071530134623742746664210672995498592661375833246940275199500991037765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38757274631797066207894055532327609614908851066131166520619581405762857553609845696625003773710438002762751024062996686219055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74196307923171798782889 : Int) * (10568354203068827687105968415911121180453263521172903757018427689827956815413891240289025023647303927 : Int) * (38757274631797066207894055532327609614908851066131166520619581405762857553609845696625003773710438002762751024062996686219055 : Int) = (261377620897347213674789800487798316665899598296003085630022773535655440013017482047603547707284263952035394959754956701701 : Int) * 3711915730941892538241961 * 31323939529706783971711810848007071530134623742746664210672995498592661375833246940275199500991037765 := rfl
  have hBridge23 : ((q11EdgeS000G005082F02LogY ^ 2) * q11EdgeS000G005082F02LogH1) = N3.frac (261377620897347213674789800487798316665899598296003085630022773535655440013017482047603547707284263952035394959754956701701) (38757274631797066207894055532327609614908851066131166520619581405762857553609845696625003773710438002762751024062996686219055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38757274631797066207894055532327609614908851066131166520619581405762857553609845696625003773710438002762751024062996686219055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38757274631797066207894055532327609614908851066131166520619581405762857553609845696625003773710438002762751024062996686219055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38757274631797066207894055532327609614908851066131166520619581405762857553609845696625003773710438002762751024062996686219055 + (261377620897347213674789800487798316665899598296003085630022773535655440013017482047603547707284263952035394959754956701701 : Int) * 1) * (38757274631797066207894055532327609614908851066131166520619581405762857553609845696625003773710438002762751024062996686219055 : Int) = (39018652252694413421568845332815407931574750664427169606249604179298512993622863178672607321417722266714786419022751642920756 : Int) * 1 * 38757274631797066207894055532327609614908851066131166520619581405762857553609845696625003773710438002762751024062996686219055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082F02LogY ^ 2) * q11EdgeS000G005082F02LogH1)) = N3.frac (39018652252694413421568845332815407931574750664427169606249604179298512993622863178672607321417722266714786419022751642920756) (38757274631797066207894055532327609614908851066131166520619581405762857553609845696625003773710438002762751024062996686219055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38757274631797066207894055532327609614908851066131166520619581405762857553609845696625003773710438002762751024062996686219055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38757274631797066207894055532327609614908851066131166520619581405762857553609845696625003773710438002762751024062996686219055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39018652252694413421568845332815407931574750664427169606249604179298512993622863178672607321417722266714786419022751642920756 : Int) * 38757274631797066207894055532327609614908851066131166520619581405762857553609845696625003773710438002762751024062996686219055 = (39018652252694413421568845332815407931574750664427169606249604179298512993622863178672607321417722266714786419022751642920756 : Int) * 38757274631797066207894055532327609614908851066131166520619581405762857553609845696625003773710438002762751024062996686219055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082F02LogY ^ 2) * q11EdgeS000G005082F02LogH1)) = q11EdgeS000G005082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F02LogY ^ 2) 0 5 q11EdgeS000G005082F02LogH1 q11EdgeS000G005082F02LogH0 q11EdgeS000G005082F02LogH1_exact hBridge32
theorem q11EdgeS000G005082F02LogP0_exact : (q11EdgeS000G005082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G005082F02LogP0 := by
  have hBridge1 : q11EdgeS000G005082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G005082F02LogP1_exact : (q11EdgeS000G005082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G005082F02LogP1 := by
  have hBridge1 : q11EdgeS000G005082F02LogP1 = N3.frac (74196307923171798782889) (3711915730941892538241961) := rfl
  have hBridge2 : q11EdgeS000G005082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082F02LogY = N3.frac (-272389992333) (1926633263219) := rfl
  have hInt4 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272389992333 : Int) * (-272389992333 : Int) * (3711915730941892538241961 : Int) = (74196307923171798782889 : Int) * 1926633263219 * 1926633263219 := rfl
  have hBridge8 : (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) = N3.frac (74196307923171798782889) (3711915730941892538241961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F02LogY ^ 2) = (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) := pow_two q11EdgeS000G005082F02LogY
  have hBridge10 : (q11EdgeS000G005082F02LogY ^ 2) = N3.frac (74196307923171798782889) (3711915730941892538241961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74196307923171798782889 : Int) * (3711915730941892538241961 : Int) = (74196307923171798782889 : Int) * 1 * 3711915730941892538241961 := rfl
  have hBridge15 : (q11EdgeS000G005082F02LogP0 * (q11EdgeS000G005082F02LogY ^ 2)) = N3.frac (74196307923171798782889) (3711915730941892538241961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74196307923171798782889 : Int) * 3711915730941892538241961 = (74196307923171798782889 : Int) * 3711915730941892538241961 := rfl
  have hBridge19 : (q11EdgeS000G005082F02LogP0 * (q11EdgeS000G005082F02LogY ^ 2)) = q11EdgeS000G005082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F02LogY ^ 2) 0 q11EdgeS000G005082F02LogP0 q11EdgeS000G005082F02LogP1 q11EdgeS000G005082F02LogP0_exact hBridge19
theorem q11EdgeS000G005082F02LogP2_exact : (q11EdgeS000G005082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G005082F02LogP2 := by
  have hBridge1 : q11EdgeS000G005082F02LogP2 = N3.frac (5505092109430126244721087249880896141759186321) (13778318393613884358227084717488943964832581125521) := rfl
  have hBridge2 : q11EdgeS000G005082F02LogP1 = N3.frac (74196307923171798782889) (3711915730941892538241961) := rfl
  have hBridge3 : q11EdgeS000G005082F02LogY = N3.frac (-272389992333) (1926633263219) := rfl
  have hInt4 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272389992333 : Int) * (-272389992333 : Int) * (3711915730941892538241961 : Int) = (74196307923171798782889 : Int) * 1926633263219 * 1926633263219 := rfl
  have hBridge8 : (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) = N3.frac (74196307923171798782889) (3711915730941892538241961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F02LogY ^ 2) = (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) := pow_two q11EdgeS000G005082F02LogY
  have hBridge10 : (q11EdgeS000G005082F02LogY ^ 2) = N3.frac (74196307923171798782889) (3711915730941892538241961) := hBridge9.trans hBridge8
  have hInt11 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13778318393613884358227084717488943964832581125521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74196307923171798782889 : Int) * (74196307923171798782889 : Int) * (13778318393613884358227084717488943964832581125521 : Int) = (5505092109430126244721087249880896141759186321 : Int) * 3711915730941892538241961 * 3711915730941892538241961 := rfl
  have hBridge15 : (q11EdgeS000G005082F02LogP1 * (q11EdgeS000G005082F02LogY ^ 2)) = N3.frac (5505092109430126244721087249880896141759186321) (13778318393613884358227084717488943964832581125521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13778318393613884358227084717488943964832581125521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13778318393613884358227084717488943964832581125521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5505092109430126244721087249880896141759186321 : Int) * 13778318393613884358227084717488943964832581125521 = (5505092109430126244721087249880896141759186321 : Int) * 13778318393613884358227084717488943964832581125521 := rfl
  have hBridge19 : (q11EdgeS000G005082F02LogP1 * (q11EdgeS000G005082F02LogY ^ 2)) = q11EdgeS000G005082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F02LogY ^ 2) 1 q11EdgeS000G005082F02LogP1 q11EdgeS000G005082F02LogP2 q11EdgeS000G005082F02LogP1_exact hBridge19
theorem q11EdgeS000G005082F02LogP3_exact : (q11EdgeS000G005082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G005082F02LogP3 := by
  have hBridge1 : q11EdgeS000G005082F02LogP3 = N3.frac (408457509296701027030181376131744914159949561354212365500282777661369) (51143956791181404180170950901936036282248282759626789297412727424010186681) := rfl
  have hBridge2 : q11EdgeS000G005082F02LogP2 = N3.frac (5505092109430126244721087249880896141759186321) (13778318393613884358227084717488943964832581125521) := rfl
  have hBridge3 : q11EdgeS000G005082F02LogY = N3.frac (-272389992333) (1926633263219) := rfl
  have hInt4 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272389992333 : Int) * (-272389992333 : Int) * (3711915730941892538241961 : Int) = (74196307923171798782889 : Int) * 1926633263219 * 1926633263219 := rfl
  have hBridge8 : (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) = N3.frac (74196307923171798782889) (3711915730941892538241961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F02LogY ^ 2) = (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) := pow_two q11EdgeS000G005082F02LogY
  have hBridge10 : (q11EdgeS000G005082F02LogY ^ 2) = N3.frac (74196307923171798782889) (3711915730941892538241961) := hBridge9.trans hBridge8
  have hInt11 : (13778318393613884358227084717488943964832581125521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51143956791181404180170950901936036282248282759626789297412727424010186681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5505092109430126244721087249880896141759186321 : Int) * (74196307923171798782889 : Int) * (51143956791181404180170950901936036282248282759626789297412727424010186681 : Int) = (408457509296701027030181376131744914159949561354212365500282777661369 : Int) * 13778318393613884358227084717488943964832581125521 * 3711915730941892538241961 := rfl
  have hBridge15 : (q11EdgeS000G005082F02LogP2 * (q11EdgeS000G005082F02LogY ^ 2)) = N3.frac (408457509296701027030181376131744914159949561354212365500282777661369) (51143956791181404180170950901936036282248282759626789297412727424010186681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51143956791181404180170950901936036282248282759626789297412727424010186681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51143956791181404180170950901936036282248282759626789297412727424010186681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (408457509296701027030181376131744914159949561354212365500282777661369 : Int) * 51143956791181404180170950901936036282248282759626789297412727424010186681 = (408457509296701027030181376131744914159949561354212365500282777661369 : Int) * 51143956791181404180170950901936036282248282759626789297412727424010186681 := rfl
  have hBridge19 : (q11EdgeS000G005082F02LogP2 * (q11EdgeS000G005082F02LogY ^ 2)) = q11EdgeS000G005082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F02LogY ^ 2) 2 q11EdgeS000G005082F02LogP2 q11EdgeS000G005082F02LogP3 q11EdgeS000G005082F02LogP2_exact hBridge19
theorem q11EdgeS000G005082F02LogP4_exact : (q11EdgeS000G005082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G005082F02LogP4 := by
  have hBridge1 : q11EdgeS000G005082F02LogP4 = N3.frac (30306039133309837072560729236837529716989169419554416660303486029942862340514138391993515041) (189842057755798690737647338472770130485664386319676752791957548476319159853534829941061815157521441) := rfl
  have hBridge2 : q11EdgeS000G005082F02LogP3 = N3.frac (408457509296701027030181376131744914159949561354212365500282777661369) (51143956791181404180170950901936036282248282759626789297412727424010186681) := rfl
  have hBridge3 : q11EdgeS000G005082F02LogY = N3.frac (-272389992333) (1926633263219) := rfl
  have hInt4 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272389992333 : Int) * (-272389992333 : Int) * (3711915730941892538241961 : Int) = (74196307923171798782889 : Int) * 1926633263219 * 1926633263219 := rfl
  have hBridge8 : (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) = N3.frac (74196307923171798782889) (3711915730941892538241961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F02LogY ^ 2) = (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) := pow_two q11EdgeS000G005082F02LogY
  have hBridge10 : (q11EdgeS000G005082F02LogY ^ 2) = N3.frac (74196307923171798782889) (3711915730941892538241961) := hBridge9.trans hBridge8
  have hInt11 : (51143956791181404180170950901936036282248282759626789297412727424010186681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189842057755798690737647338472770130485664386319676752791957548476319159853534829941061815157521441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (408457509296701027030181376131744914159949561354212365500282777661369 : Int) * (74196307923171798782889 : Int) * (189842057755798690737647338472770130485664386319676752791957548476319159853534829941061815157521441 : Int) = (30306039133309837072560729236837529716989169419554416660303486029942862340514138391993515041 : Int) * 51143956791181404180170950901936036282248282759626789297412727424010186681 * 3711915730941892538241961 := rfl
  have hBridge15 : (q11EdgeS000G005082F02LogP3 * (q11EdgeS000G005082F02LogY ^ 2)) = N3.frac (30306039133309837072560729236837529716989169419554416660303486029942862340514138391993515041) (189842057755798690737647338472770130485664386319676752791957548476319159853534829941061815157521441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189842057755798690737647338472770130485664386319676752791957548476319159853534829941061815157521441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189842057755798690737647338472770130485664386319676752791957548476319159853534829941061815157521441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30306039133309837072560729236837529716989169419554416660303486029942862340514138391993515041 : Int) * 189842057755798690737647338472770130485664386319676752791957548476319159853534829941061815157521441 = (30306039133309837072560729236837529716989169419554416660303486029942862340514138391993515041 : Int) * 189842057755798690737647338472770130485664386319676752791957548476319159853534829941061815157521441 := rfl
  have hBridge19 : (q11EdgeS000G005082F02LogP3 * (q11EdgeS000G005082F02LogY ^ 2)) = q11EdgeS000G005082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F02LogY ^ 2) 3 q11EdgeS000G005082F02LogP3 q11EdgeS000G005082F02LogP4 q11EdgeS000G005082F02LogP3_exact hBridge19
theorem q11EdgeS000G005082F02LogP5_exact : (q11EdgeS000G005082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G005082F02LogP5 := by
  have hBridge1 : q11EdgeS000G005082F02LogP5 = N3.frac (2248596211466751258237965795001022973665818424138090783914393207486913935374095488627700122651408963309424714933449) (704677720578128476507164646042320174816524564838748482193083298286597410065633558120454614067462509141140927710236303385801) := rfl
  have hBridge2 : q11EdgeS000G005082F02LogP4 = N3.frac (30306039133309837072560729236837529716989169419554416660303486029942862340514138391993515041) (189842057755798690737647338472770130485664386319676752791957548476319159853534829941061815157521441) := rfl
  have hBridge3 : q11EdgeS000G005082F02LogY = N3.frac (-272389992333) (1926633263219) := rfl
  have hInt4 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272389992333 : Int) * (-272389992333 : Int) * (3711915730941892538241961 : Int) = (74196307923171798782889 : Int) * 1926633263219 * 1926633263219 := rfl
  have hBridge8 : (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) = N3.frac (74196307923171798782889) (3711915730941892538241961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F02LogY ^ 2) = (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) := pow_two q11EdgeS000G005082F02LogY
  have hBridge10 : (q11EdgeS000G005082F02LogY ^ 2) = N3.frac (74196307923171798782889) (3711915730941892538241961) := hBridge9.trans hBridge8
  have hInt11 : (189842057755798690737647338472770130485664386319676752791957548476319159853534829941061815157521441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (704677720578128476507164646042320174816524564838748482193083298286597410065633558120454614067462509141140927710236303385801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30306039133309837072560729236837529716989169419554416660303486029942862340514138391993515041 : Int) * (74196307923171798782889 : Int) * (704677720578128476507164646042320174816524564838748482193083298286597410065633558120454614067462509141140927710236303385801 : Int) = (2248596211466751258237965795001022973665818424138090783914393207486913935374095488627700122651408963309424714933449 : Int) * 189842057755798690737647338472770130485664386319676752791957548476319159853534829941061815157521441 * 3711915730941892538241961 := rfl
  have hBridge15 : (q11EdgeS000G005082F02LogP4 * (q11EdgeS000G005082F02LogY ^ 2)) = N3.frac (2248596211466751258237965795001022973665818424138090783914393207486913935374095488627700122651408963309424714933449) (704677720578128476507164646042320174816524564838748482193083298286597410065633558120454614067462509141140927710236303385801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (704677720578128476507164646042320174816524564838748482193083298286597410065633558120454614067462509141140927710236303385801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (704677720578128476507164646042320174816524564838748482193083298286597410065633558120454614067462509141140927710236303385801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2248596211466751258237965795001022973665818424138090783914393207486913935374095488627700122651408963309424714933449 : Int) * 704677720578128476507164646042320174816524564838748482193083298286597410065633558120454614067462509141140927710236303385801 = (2248596211466751258237965795001022973665818424138090783914393207486913935374095488627700122651408963309424714933449 : Int) * 704677720578128476507164646042320174816524564838748482193083298286597410065633558120454614067462509141140927710236303385801 := rfl
  have hBridge19 : (q11EdgeS000G005082F02LogP4 * (q11EdgeS000G005082F02LogY ^ 2)) = q11EdgeS000G005082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F02LogY ^ 2) 4 q11EdgeS000G005082F02LogP4 q11EdgeS000G005082F02LogP5 q11EdgeS000G005082F02LogP4_exact hBridge19
theorem q11EdgeS000G005082F02LogP6_exact : (q11EdgeS000G005082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G005082F02LogP6 := by
  have hBridge1 : q11EdgeS000G005082F02LogP6 = N3.frac (166837536900864605925010604866693586512418572924542114780529769669939375994231331728317945815394311253431073356706222879944769320834954161) (2615704316258230472785772691320581730546630065943941243100226260979742429968380450690854451281029636380465884543593741345775590935216583256469795761) := rfl
  have hBridge2 : q11EdgeS000G005082F02LogP5 = N3.frac (2248596211466751258237965795001022973665818424138090783914393207486913935374095488627700122651408963309424714933449) (704677720578128476507164646042320174816524564838748482193083298286597410065633558120454614067462509141140927710236303385801) := rfl
  have hBridge3 : q11EdgeS000G005082F02LogY = N3.frac (-272389992333) (1926633263219) := rfl
  have hInt4 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272389992333 : Int) * (-272389992333 : Int) * (3711915730941892538241961 : Int) = (74196307923171798782889 : Int) * 1926633263219 * 1926633263219 := rfl
  have hBridge8 : (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) = N3.frac (74196307923171798782889) (3711915730941892538241961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F02LogY ^ 2) = (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) := pow_two q11EdgeS000G005082F02LogY
  have hBridge10 : (q11EdgeS000G005082F02LogY ^ 2) = N3.frac (74196307923171798782889) (3711915730941892538241961) := hBridge9.trans hBridge8
  have hInt11 : (704677720578128476507164646042320174816524564838748482193083298286597410065633558120454614067462509141140927710236303385801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2615704316258230472785772691320581730546630065943941243100226260979742429968380450690854451281029636380465884543593741345775590935216583256469795761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2248596211466751258237965795001022973665818424138090783914393207486913935374095488627700122651408963309424714933449 : Int) * (74196307923171798782889 : Int) * (2615704316258230472785772691320581730546630065943941243100226260979742429968380450690854451281029636380465884543593741345775590935216583256469795761 : Int) = (166837536900864605925010604866693586512418572924542114780529769669939375994231331728317945815394311253431073356706222879944769320834954161 : Int) * 704677720578128476507164646042320174816524564838748482193083298286597410065633558120454614067462509141140927710236303385801 * 3711915730941892538241961 := rfl
  have hBridge15 : (q11EdgeS000G005082F02LogP5 * (q11EdgeS000G005082F02LogY ^ 2)) = N3.frac (166837536900864605925010604866693586512418572924542114780529769669939375994231331728317945815394311253431073356706222879944769320834954161) (2615704316258230472785772691320581730546630065943941243100226260979742429968380450690854451281029636380465884543593741345775590935216583256469795761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2615704316258230472785772691320581730546630065943941243100226260979742429968380450690854451281029636380465884543593741345775590935216583256469795761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2615704316258230472785772691320581730546630065943941243100226260979742429968380450690854451281029636380465884543593741345775590935216583256469795761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166837536900864605925010604866693586512418572924542114780529769669939375994231331728317945815394311253431073356706222879944769320834954161 : Int) * 2615704316258230472785772691320581730546630065943941243100226260979742429968380450690854451281029636380465884543593741345775590935216583256469795761 = (166837536900864605925010604866693586512418572924542114780529769669939375994231331728317945815394311253431073356706222879944769320834954161 : Int) * 2615704316258230472785772691320581730546630065943941243100226260979742429968380450690854451281029636380465884543593741345775590935216583256469795761 := rfl
  have hBridge19 : (q11EdgeS000G005082F02LogP5 * (q11EdgeS000G005082F02LogY ^ 2)) = q11EdgeS000G005082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F02LogY ^ 2) 5 q11EdgeS000G005082F02LogP5 q11EdgeS000G005082F02LogP6 q11EdgeS000G005082F02LogP5_exact hBridge19
def q11EdgeS000G005082F02LogPositive : QI := ⟨((3497619365655 : Rat) / 1099511627776), ((1748809682849 : Rat) / 549755813888)⟩
theorem q11EdgeS000G005082F02LogPositive_exact : logPos q11EdgeS000G005082F02LogArgument q11EdgeS000G005082F02LogK = q11EdgeS000G005082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G005082F02LogArgument q11EdgeS000G005082F02LogK q11EdgeS000G005082F02LogDown q11EdgeS000G005082F02LogUp q11EdgeS000G005082F02LogY q11EdgeS000G005082F02LogH0 q11EdgeS000G005082F02LogP6 q11EdgeS000G005082F02LogPositive
    q11EdgeS000G005082F02LogDown_exact q11EdgeS000G005082F02LogUp_exact q11EdgeS000G005082F02LogY_exact q11EdgeS000G005082F02LogH0_exact q11EdgeS000G005082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F02LogDown = N3.frac (827121635443) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G005082F02LogUp = N3.frac (206780408861) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G005082F02LogY = N3.frac (-272389992333) (1926633263219) := rfl
  have hBridge7 : q11EdgeS000G005082F02LogH0 = N3.frac (39018652252694413421568845332815407931574750664427169606249604179298512993622863178672607321417722266714786419022751642920756) (38757274631797066207894055532327609614908851066131166520619581405762857553609845696625003773710438002762751024062996686219055) := rfl
  have hBridge8 : q11EdgeS000G005082F02LogP6 = N3.frac (166837536900864605925010604866693586512418572924542114780529769669939375994231331728317945815394311253431073356706222879944769320834954161) (2615704316258230472785772691320581730546630065943941243100226260979742429968380450690854451281029636380465884543593741345775590935216583256469795761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (827121635443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 827121635442 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G005082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1926633263219 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926633263218 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-272389992333 : Int) * 1 < (0 : Int) * 1926633263219 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272389992332 rfl
  have hBridge16 : q11EdgeS000G005082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G005082F02LogY) = N3.frac (272389992333) (1926633263219) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-272389992333) (1926633263219))
  have hInt18 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38757274631797066207894055532327609614908851066131166520619581405762857553609845696625003773710438002762751024062996686219055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74671054497334148366305518068080342658941759682786356523100386373494709580577600247655695315491930612864587942952125297398201341708438045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-272389992333 : Int) * (39018652252694413421568845332815407931574750664427169606249604179298512993622863178672607321417722266714786419022751642920756 : Int) * (74671054497334148366305518068080342658941759682786356523100386373494709580577600247655695315491930612864587942952125297398201341708438045 : Int) = (-10628290387955424450493070077037251799785913722099703384883220311283406711651232579132139517398093034920764053775339845367747880566563748 : Int) * 1926633263219 * 38757274631797066207894055532327609614908851066131166520619581405762857553609845696625003773710438002762751024062996686219055 := rfl
  have hBridge22 : (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogH0) = N3.frac (-10628290387955424450493070077037251799785913722099703384883220311283406711651232579132139517398093034920764053775339845367747880566563748) (74671054497334148366305518068080342658941759682786356523100386373494709580577600247655695315491930612864587942952125297398201341708438045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (74671054497334148366305518068080342658941759682786356523100386373494709580577600247655695315491930612864587942952125297398201341708438045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74671054497334148366305518068080342658941759682786356523100386373494709580577600247655695315491930612864587942952125297398201341708438045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10628290387955424450493070077037251799785913722099703384883220311283406711651232579132139517398093034920764053775339845367747880566563748 : Int) * (74671054497334148366305518068080342658941759682786356523100386373494709580577600247655695315491930612864587942952125297398201341708438045 : Int) = (-21256580775910848900986140154074503599571827444199406769766440622566813423302465158264279034796186069841528107550679690735495761133127496 : Int) * 1 * 74671054497334148366305518068080342658941759682786356523100386373494709580577600247655695315491930612864587942952125297398201341708438045 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogH0)) = N3.frac (-21256580775910848900986140154074503599571827444199406769766440622566813423302465158264279034796186069841528107550679690735495761133127496) (74671054497334148366305518068080342658941759682786356523100386373494709580577600247655695315491930612864587942952125297398201341708438045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2615704316258230472785772691320581730546630065943941243100226260979742429968380450690854451281029636380465884543593741345775590935216583256469795761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5039502942448617771649838413795348377980448056593192676716188289468640285904093406703006834430941783169945986965727304350436667383994401825936000201125883414659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272389992333 : Int) * (166837536900864605925010604866693586512418572924542114780529769669939375994231331728317945815394311253431073356706222879944769320834954161 : Int) * (5039502942448617771649838413795348377980448056593192676716188289468640285904093406703006834430941783169945986965727304350436667383994401825936000201125883414659 : Int) = (45444875397283114588984705032582358517177967288202828032604109938073042567643476701704904899641565875693905691577168624401544894765686781073196447613 : Int) * 1926633263219 * 2615704316258230472785772691320581730546630065943941243100226260979742429968380450690854451281029636380465884543593741345775590935216583256469795761 := rfl
  have hBridge32 : ((-q11EdgeS000G005082F02LogY) * q11EdgeS000G005082F02LogP6) = N3.frac (45444875397283114588984705032582358517177967288202828032604109938073042567643476701704904899641565875693905691577168624401544894765686781073196447613) (5039502942448617771649838413795348377980448056593192676716188289468640285904093406703006834430941783169945986965727304350436667383994401825936000201125883414659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1926633263219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-272389992333 : Int) * (-272389992333 : Int) * (3711915730941892538241961 : Int) = (74196307923171798782889 : Int) * 1926633263219 * 1926633263219 := rfl
  have hBridge37 : (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) = N3.frac (74196307923171798782889) (3711915730941892538241961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G005082F02LogY ^ 2) = (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogY) := pow_two q11EdgeS000G005082F02LogY
  have hBridge39 : (q11EdgeS000G005082F02LogY ^ 2) = N3.frac (74196307923171798782889) (3711915730941892538241961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3711915730941892538241961 - (74196307923171798782889 : Int) * 1) * (3711915730941892538241961 : Int) = (3637719423018720739459072 : Int) * 1 * 3711915730941892538241961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G005082F02LogY ^ 2)) = N3.frac (3637719423018720739459072) (3711915730941892538241961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5039502942448617771649838413795348377980448056593192676716188289468640285904093406703006834430941783169945986965727304350436667383994401825936000201125883414659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3711915730941892538241961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4938769914222578737993673835379752054031942308006702575415143661163495372634207482342154347378049573180771775971847667581938438715131859094607429165070751367168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3637719423018720739459072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (45444875397283114588984705032582358517177967288202828032604109938073042567643476701704904899641565875693905691577168624401544894765686781073196447613 : Int) * 3711915730941892538241961 * (4938769914222578737993673835379752054031942308006702575415143661163495372634207482342154347378049573180771775971847667581938438715131859094607429165070751367168 : Int) = (45444875397283114588984705032582358517177967288202828032604109938073042567643476701704904899641565875693905691577168624401544894765686781073196447613 : Int) * 5039502942448617771649838413795348377980448056593192676716188289468640285904093406703006834430941783169945986965727304350436667383994401825936000201125883414659 * (3637719423018720739459072 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G005082F02LogY) * q11EdgeS000G005082F02LogP6) / ((1 : Rat) - (q11EdgeS000G005082F02LogY ^ 2))) = N3.frac (45444875397283114588984705032582358517177967288202828032604109938073042567643476701704904899641565875693905691577168624401544894765686781073196447613) (4938769914222578737993673835379752054031942308006702575415143661163495372634207482342154347378049573180771775971847667581938438715131859094607429165070751367168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4938769914222578737993673835379752054031942308006702575415143661163495372634207482342154347378049573180771775971847667581938438715131859094607429165070751367168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2469384957111289368996836917689876027015971154003351287707571830581747686317103741171077173689024786590385887985923833790969219357565929547303714582535375683584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (45444875397283114588984705032582358517177967288202828032604109938073042567643476701704904899641565875693905691577168624401544894765686781073196447613 : Int) * (2469384957111289368996836917689876027015971154003351287707571830581747686317103741171077173689024786590385887985923833790969219357565929547303714582535375683584 : Int) = (45444875397283114588984705032582358517177967288202828032604109938073042567643476701704904899641565875693905691577168624401544894765686781073196447613 : Int) * 1 * 4938769914222578737993673835379752054031942308006702575415143661163495372634207482342154347378049573180771775971847667581938438715131859094607429165070751367168 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G005082F02LogY) * q11EdgeS000G005082F02LogP6) / ((1 : Rat) - (q11EdgeS000G005082F02LogY ^ 2)))) = N3.frac (45444875397283114588984705032582358517177967288202828032604109938073042567643476701704904899641565875693905691577168624401544894765686781073196447613) (2469384957111289368996836917689876027015971154003351287707571830581747686317103741171077173689024786590385887985923833790969219357565929547303714582535375683584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G005082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G005082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G005082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G005082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((206780408861 : Int) * 1099511627776 - (827121635443 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G005082F02LogUp - q11EdgeS000G005082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827121635443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (827121635443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (827121635443 : Int) = (1 : Int) * 1099511627776 * (827121635443 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G005082F02LogUp - q11EdgeS000G005082F02LogDown) / q11EdgeS000G005082F02LogDown) = N3.frac (1) (827121635443) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (74671054497334148366305518068080342658941759682786356523100386373494709580577600247655695315491930612864587942952125297398201341708438045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2469384957111289368996836917689876027015971154003351287707571830581747686317103741171077173689024786590385887985923833790969219357565929547303714582535375683584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (135816172641120915294826030472943181485878413470184320823916450681996122747440705764409244552896363262471223839225810858503307064666126125101704302039445662597120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-21256580775910848900986140154074503599571827444199406769766440622566813423302465158264279034796186069841528107550679690735495761133127496 : Int) * 2469384957111289368996836917689876027015971154003351287707571830581747686317103741171077173689024786590385887985923833790969219357565929547303714582535375683584 - (45444875397283114588984705032582358517177967288202828032604109938073042567643476701704904899641565875693905691577168624401544894765686781073196447613 : Int) * 74671054497334148366305518068080342658941759682786356523100386373494709580577600247655695315491930612864587942952125297398201341708438045) * (135816172641120915294826030472943181485878413470184320823916450681996122747440705764409244552896363262471223839225810858503307064666126125101704302039445662597120 : Int) = (-38662738380248090383866587018284047742972634257755821151478956718214551044408411623040926694652043498756711998917381922215272414822340940261942744039649129540571 : Int) * 74671054497334148366305518068080342658941759682786356523100386373494709580577600247655695315491930612864587942952125297398201341708438045 * 2469384957111289368996836917689876027015971154003351287707571830581747686317103741171077173689024786590385887985923833790969219357565929547303714582535375683584 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082F02LogY) * q11EdgeS000G005082F02LogP6) / ((1 : Rat) - (q11EdgeS000G005082F02LogY ^ 2))))) = N3.frac (-38662738380248090383866587018284047742972634257755821151478956718214551044408411623040926694652043498756711998917381922215272414822340940261942744039649129540571) (135816172641120915294826030472943181485878413470184320823916450681996122747440705764409244552896363262471223839225810858503307064666126125101704302039445662597120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G005082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (135816172641120915294826030472943181485878413470184320823916450681996122747440705764409244552896363262471223839225810858503307064666126125101704302039445662597120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2590487912008684450050850495776046399800842542079626480558709157600328879307569613731560603197028413056778408798710076494279996198008081914934240380085862400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-38662738380248090383866587018284047742972634257755821151478956718214551044408411623040926694652043498756711998917381922215272414822340940261942744039649129540571 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 135816172641120915294826030472943181485878413470184320823916450681996122747440705764409244552896363262471223839225810858503307064666126125101704302039445662597120) * (2590487912008684450050850495776046399800842542079626480558709157600328879307569613731560603197028413056778408798710076494279996198008081914934240380085862400000000000000000000 : Int) = (8240513750513660927984176180050795785038790309138458812295970271106879462750190230961973669333749415900512903791727906423173442123440499966470815874424099911101191501970571729 : Int) * 135816172641120915294826030472943181485878413470184320823916450681996122747440705764409244552896363262471223839225810858503307064666126125101704302039445662597120 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082F02LogY) * q11EdgeS000G005082F02LogP6) / ((1 : Rat) - (q11EdgeS000G005082F02LogY ^ 2))))) + ((q11EdgeS000G005082F02LogK : Rat) * L2.lo)) = N3.frac (8240513750513660927984176180050795785038790309138458812295970271106879462750190230961973669333749415900512903791727906423173442123440499966470815874424099911101191501970571729) (2590487912008684450050850495776046399800842542079626480558709157600328879307569613731560603197028413056778408798710076494279996198008081914934240380085862400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (74671054497334148366305518068080342658941759682786356523100386373494709580577600247655695315491930612864587942952125297398201341708438045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2469384957111289368996836917689876027015971154003351287707571830581747686317103741171077173689024786590385887985923833790969219357565929547303714582535375683584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (135816172641120915294826030472943181485878413470184320823916450681996122747440705764409244552896363262471223839225810858503307064666126125101704302039445662597120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-21256580775910848900986140154074503599571827444199406769766440622566813423302465158264279034796186069841528107550679690735495761133127496 : Int) * 2469384957111289368996836917689876027015971154003351287707571830581747686317103741171077173689024786590385887985923833790969219357565929547303714582535375683584 + (45444875397283114588984705032582358517177967288202828032604109938073042567643476701704904899641565875693905691577168624401544894765686781073196447613 : Int) * 74671054497334148366305518068080342658941759682786356523100386373494709580577600247655695315491930612864587942952125297398201341708438045) * (135816172641120915294826030472943181485878413470184320823916450681996122747440705764409244552896363262471223839225810858503307064666126125101704302039445662597120 : Int) = (-38662738375249154090165444413495730189388574820866244749776645634628098951220376940600144257464503959796139752591052296141783866138171001837717198121597520303141 : Int) * 74671054497334148366305518068080342658941759682786356523100386373494709580577600247655695315491930612864587942952125297398201341708438045 * 2469384957111289368996836917689876027015971154003351287707571830581747686317103741171077173689024786590385887985923833790969219357565929547303714582535375683584 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082F02LogY) * q11EdgeS000G005082F02LogP6) / ((1 : Rat) - (q11EdgeS000G005082F02LogY ^ 2))))) = N3.frac (-38662738375249154090165444413495730189388574820866244749776645634628098951220376940600144257464503959796139752591052296141783866138171001837717198121597520303141) (135816172641120915294826030472943181485878413470184320823916450681996122747440705764409244552896363262471223839225810858503307064666126125101704302039445662597120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (135816172641120915294826030472943181485878413470184320823916450681996122747440705764409244552896363262471223839225810858503307064666126125101704302039445662597120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827121635443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (135816172641120915294826030472943181485878413470184320823916450681996122747440705764409244552896363262471223839225810858503307064666126125101704302039445662597120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-38662738375249154090165444413495730189388574820866244749776645634628098951220376940600144257464503959796139752591052296141783866138171001837717198121597520303141 : Int) * 827121635443 + (1 : Int) * 135816172641120915294826030472943181485878413470184320823916450681996122747440705764409244552896363262471223839225810858503307064666126125101704302039445662597120) * (135816172641120915294826030472943181485878413470184320823916450681996122747440705764409244552896363262471223839225810858503307064666126125101704302039445662597120 : Int) = (-38662738375084950704809215863650075646823842828177282937395841162092182188084825545334813738499336491227472491594365119390938276713008992927964334290292726027301 : Int) * 135816172641120915294826030472943181485878413470184320823916450681996122747440705764409244552896363262471223839225810858503307064666126125101704302039445662597120 * 827121635443 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082F02LogY) * q11EdgeS000G005082F02LogP6) / ((1 : Rat) - (q11EdgeS000G005082F02LogY ^ 2))))) + ((q11EdgeS000G005082F02LogUp - q11EdgeS000G005082F02LogDown) / q11EdgeS000G005082F02LogDown)) = N3.frac (-38662738375084950704809215863650075646823842828177282937395841162092182188084825545334813738499336491227472491594365119390938276713008992927964334290292726027301) (135816172641120915294826030472943181485878413470184320823916450681996122747440705764409244552896363262471223839225810858503307064666126125101704302039445662597120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G005082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (135816172641120915294826030472943181485878413470184320823916450681996122747440705764409244552896363262471223839225810858503307064666126125101704302039445662597120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2590487912008684450050850495776046399800842542079626480558709157600328879307569613731560603197028413056778408798710076494279996198008081914934240380085862400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-38662738375084950704809215863650075646823842828177282937395841162092182188084825545334813738499336491227472491594365119390938276713008992927964334290292726027301 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 135816172641120915294826030472943181485878413470184320823916450681996122747440705764409244552896363262471223839225810858503307064666126125101704302039445662597120) * (2590487912008684450050850495776046399800842542079626480558709157600328879307569613731560603197028413056778408798710076494279996198008081914934240380085862400000000000000000000 : Int) = (8240513750612140002075829088716254019303601282915147466652211642709382103673559988254074453061202848676988537986817220295256920236719098782894135597032418891104138765882719791 : Int) * 135816172641120915294826030472943181485878413470184320823916450681996122747440705764409244552896363262471223839225810858503307064666126125101704302039445662597120 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082F02LogY) * q11EdgeS000G005082F02LogP6) / ((1 : Rat) - (q11EdgeS000G005082F02LogY ^ 2))))) + ((q11EdgeS000G005082F02LogUp - q11EdgeS000G005082F02LogDown) / q11EdgeS000G005082F02LogDown)) + ((q11EdgeS000G005082F02LogK : Rat) * L2.hi)) = N3.frac (8240513750612140002075829088716254019303601282915147466652211642709382103673559988254074453061202848676988537986817220295256920236719098782894135597032418891104138765882719791) (2590487912008684450050850495776046399800842542079626480558709157600328879307569613731560603197028413056778408798710076494279996198008081914934240380085862400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2590487912008684450050850495776046399800842542079626480558709157600328879307569613731560603197028413056778408798710076494279996198008081914934240380085862400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497619365655 : Int) * 2590487912008684450050850495776046399800842542079626480558709157600328879307569613731560603197028413056778408798710076494279996198008081914934240380085862400000000000000000000 ≤ (8240513750513660927984176180050795785038790309138458812295970271106879462750190230961973669333749415900512903791727906423173442123440499966470815874424099911101191501970571729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1025720014894018568558466156890709739680281440381402878327342497167330479118689119622710633401542040890624544847910698684150801742024674851622757896912088984761633402156744704 rfl
  have hInt115 : (8240513750513660927984176180050795785038790309138458812295970271106879462750190230961973669333749415900512903791727906423173442123440499966470815874424099911101191501970571729 : Int) * 1099511627776 < ((3497619365655 : Int)+1) * 2590487912008684450050850495776046399800842542079626480558709157600328879307569613731560603197028413056778408798710076494279996198008081914934240380085862400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564767897114665881492384338885336660120561101698223602231366660432998400188880494108849969795486372166153863950799377810129194455983407063311482483173773415238366597843255295 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082F02LogY) * q11EdgeS000G005082F02LogP6) / ((1 : Rat) - (q11EdgeS000G005082F02LogY ^ 2))))) + ((q11EdgeS000G005082F02LogK : Rat) * L2.lo))) = N3.frac (3497619365655) 1099511627776 := root129_rdn_cert (3497619365655 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2590487912008684450050850495776046399800842542079626480558709157600328879307569613731560603197028413056778408798710076494279996198008081914934240380085862400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497619365698 : Int)-1) * 2590487912008684450050850495776046399800842542079626480558709157600328879307569613731560603197028413056778408798710076494279996198008081914934240380085862400000000000000000000 < (8240513750612140002075829088716254019303601282915147466652211642709382103673559988254074453061202848676988537986817220295256920236719098782894135597032418891104138765882719791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 504114766915869887585784315741813362199487347419074570684138234946631067568543965714821910428064406750510416499569950811012466255756504915142252115382407606293010912500514815 rfl
  have hInt119 : (8240513750612140002075829088716254019303601282915147466652211642709382103673559988254074453061202848676988537986817220295256920236719098782894135597032418891104138765882719791 : Int) * 1099511627776 ≤ (3497619365698 : Int) * 2590487912008684450050850495776046399800842542079626480558709157600328879307569613731560603197028413056778408798710076494279996198008081914934240380085862400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2086373145092814562465066180034233037601355194660551909874570922653697811739025648016738692768964006306267992299140125683267529942251576999791988264703454793706989087499485184 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082F02LogY) * q11EdgeS000G005082F02LogP6) / ((1 : Rat) - (q11EdgeS000G005082F02LogY ^ 2))))) + ((q11EdgeS000G005082F02LogUp - q11EdgeS000G005082F02LogDown) / q11EdgeS000G005082F02LogDown)) + ((q11EdgeS000G005082F02LogK : Rat) * L2.hi))) = N3.frac (3497619365698) 1099511627776 := root129_rup_cert (3497619365698 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G005082F02LogPositive.lo = N3.frac (3497619365655) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G005082F02LogPositive.hi = N3.frac (1748809682849) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497619365655 : Int) * 1099511627776 = (3497619365655 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082F02LogY) * q11EdgeS000G005082F02LogP6) / ((1 : Rat) - (q11EdgeS000G005082F02LogY ^ 2))))) + ((q11EdgeS000G005082F02LogK : Rat) * L2.lo))) = q11EdgeS000G005082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497619365698 : Int) * 549755813888 = (1748809682849 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G005082F02LogY * q11EdgeS000G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082F02LogY) * q11EdgeS000G005082F02LogP6) / ((1 : Rat) - (q11EdgeS000G005082F02LogY ^ 2))))) + ((q11EdgeS000G005082F02LogUp - q11EdgeS000G005082F02LogDown) / q11EdgeS000G005082F02LogDown)) + ((q11EdgeS000G005082F02LogK : Rat) * L2.hi))) = q11EdgeS000G005082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G005082F02LogValue : QI := ⟨((3497619365655 : Rat) / 1099511627776), ((1748809682849 : Rat) / 549755813888)⟩
theorem q11EdgeS000G005082F02LogValue_exact : logI q11EdgeS000G005082F02LogArgument = q11EdgeS000G005082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G005082F02LogArgument q11EdgeS000G005082F02LogK q11EdgeS000G005082F02LogPositive q11EdgeS000G005082F02LogValue q11EdgeS000G005082F02LogK_exact q11EdgeS000G005082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F02LogArgument = N3.frac (146931546716487140305187961580572059632361) (6103732857230893568861166513834025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6103732857230893568861166513834025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103732857230893568861166513834024999999 rfl
  have hInt7 : (0 : Int) * 6103732857230893568861166513834025000000 < (146931546716487140305187961580572059632361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146931546716487140305187961580572059632360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G005082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082F02LogPositive.lo = N3.frac (3497619365655) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G005082F02LogPositive.hi = N3.frac (1748809682849) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G005082F02LogValue.lo = N3.frac (3497619365655) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G005082F02LogValue.hi = N3.frac (1748809682849) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3497619365655 : Int) * 1099511627776 = (3497619365655 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G005082F02LogPositive.lo = q11EdgeS000G005082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1748809682849 : Int) * 549755813888 = (1748809682849 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G005082F02LogPositive.hi = q11EdgeS000G005082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G005082F02AtanMagnitude : Rat := ((383315766865627620269 : Rat) / 754711006250000000)
def q11EdgeS000G005082F02AtanReduced : Rat := ((754711006250000000 : Rat) / 383315766865627620269)
def q11EdgeS000G005082F02AtanRatio : Rat := ((754711006250000000 : Rat) / 383315766865627620269)
def q11EdgeS000G005082F02AtanDown : Rat := ((33825471 : Rat) / 17179869184)
def q11EdgeS000G005082F02AtanUp : Rat := ((2164830145 : Rat) / 1099511627776)
def q11EdgeS000G005082F02AtanIndex : Nat := 0
theorem q11EdgeS000G005082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G005082F02AtanArgument = q11EdgeS000G005082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G005082F02AtanArgument = N3.frac (383315766865627620269) (754711006250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (0 : Int) * 754711006250000000 ≤ (383315766865627620269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383315766865627620269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G005082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G005082F02AtanMagnitude = N3.frac (383315766865627620269) (754711006250000000) := rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (383315766865627620269 : Int) * 754711006250000000 = (383315766865627620269 : Int) * 754711006250000000 := rfl
  have hBridge11 : q11EdgeS000G005082F02AtanArgument = q11EdgeS000G005082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G005082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G005082F02AtanMagnitude = q11EdgeS000G005082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G005082F02AtanMagnitude = N3.frac (383315766865627620269) (754711006250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (1 : Int) * 754711006250000000 < (383315766865627620269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382561055859377620268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G005082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (383315766865627620269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (383315766865627620269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 754711006250000000 * (383315766865627620269 : Int) = (754711006250000000 : Int) * 1 * (383315766865627620269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G005082F02AtanMagnitude) = N3.frac (754711006250000000) (383315766865627620269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G005082F02AtanReduced = N3.frac (754711006250000000) (383315766865627620269) := rfl
  have hInt14 : (383315766865627620269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (383315766865627620269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (754711006250000000 : Int) * 383315766865627620269 = (754711006250000000 : Int) * 383315766865627620269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G005082F02AtanMagnitude) = q11EdgeS000G005082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G005082F02AtanIndex_exact : atIdx q11EdgeS000G005082F02AtanReduced = q11EdgeS000G005082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G005082F02AtanReduced = N3.frac (754711006250000000) (383315766865627620269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (383315766865627620269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383315766865627620268 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (754711006250000000 : Int) * 8 < (1 : Int) * 383315766865627620269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377278078815627620268 rfl
  have hBridge13 : q11EdgeS000G005082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G005082F02AtanIndex]
theorem q11EdgeS000G005082F02AtanRatio_exact : (q11EdgeS000G005082F02AtanReduced - (q11EdgeS000G005082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G005082F02AtanReduced * ((q11EdgeS000G005082F02AtanIndex : Rat) / 4)) = q11EdgeS000G005082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G005082F02AtanReduced = N3.frac (754711006250000000) (383315766865627620269) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G005082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G005082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G005082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G005082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (383315766865627620269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383315766865627620269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((754711006250000000 : Int) * 1 - (0 : Int) * 383315766865627620269) * (383315766865627620269 : Int) = (754711006250000000 : Int) * 383315766865627620269 * 1 := rfl
  have hBridge16 : (q11EdgeS000G005082F02AtanReduced - ((q11EdgeS000G005082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (754711006250000000) (383315766865627620269) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (383315766865627620269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (754711006250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 383315766865627620269 * 1 := rfl
  have hBridge22 : (q11EdgeS000G005082F02AtanReduced * ((q11EdgeS000G005082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G005082F02AtanReduced * ((q11EdgeS000G005082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (383315766865627620269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (383315766865627620269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (754711006250000000 : Int) * 1 * (383315766865627620269 : Int) = (754711006250000000 : Int) * 383315766865627620269 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082F02AtanReduced - ((q11EdgeS000G005082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082F02AtanReduced * ((q11EdgeS000G005082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (754711006250000000) (383315766865627620269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G005082F02AtanRatio = N3.frac (754711006250000000) (383315766865627620269) := rfl
  have hInt35 : (383315766865627620269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (383315766865627620269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (754711006250000000 : Int) * 383315766865627620269 = (754711006250000000 : Int) * 383315766865627620269 := rfl
  have hBridge38 : ((q11EdgeS000G005082F02AtanReduced - ((q11EdgeS000G005082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082F02AtanReduced * ((q11EdgeS000G005082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G005082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G005082F02AtanDown_exact : rdn q11EdgeS000G005082F02AtanRatio = q11EdgeS000G005082F02AtanDown := by
  have hBridge1 : q11EdgeS000G005082F02AtanRatio = N3.frac (754711006250000000) (383315766865627620269) := rfl
  have hInt2 : 0 < (383315766865627620269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2164830144 : Int) * 383315766865627620269 ≤ (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201213339762683411264 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 < ((2164830144 : Int)+1) * 383315766865627620269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182102427102944209004 rfl
  have hBridge5 : (rdn q11EdgeS000G005082F02AtanRatio) = N3.frac (2164830144) 1099511627776 := root129_rdn_cert (2164830144 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082F02AtanDown = N3.frac (33825471) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2164830144 : Int) * 17179869184 = (33825471 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G005082F02AtanRatio) = q11EdgeS000G005082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G005082F02AtanUp_exact : rup q11EdgeS000G005082F02AtanRatio = q11EdgeS000G005082F02AtanUp := by
  have hBridge1 : q11EdgeS000G005082F02AtanRatio = N3.frac (754711006250000000) (383315766865627620269) := rfl
  have hInt2 : 0 < (383315766865627620269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2164830145 : Int)-1) * 383315766865627620269 < (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201213339762683411263 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 ≤ (2164830145 : Int) * 383315766865627620269 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182102427102944209005 rfl
  have hBridge5 : (rup q11EdgeS000G005082F02AtanRatio) = N3.frac (2164830145) 1099511627776 := root129_rup_cert (2164830145 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082F02AtanUp = N3.frac (2164830145) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2164830145 : Int) * 1099511627776 = (2164830145 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G005082F02AtanRatio) = q11EdgeS000G005082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G005082F02AtanH0 : Rat := ((862300611482431190117590910042590248330103495473338270625497804513390189787130960746413980112931009892957 : Rat) / (385 * 2 ^ 340))
def q11EdgeS000G005082F02AtanH1 : Rat := ((2921585093258603624524313501221423484961526439529062799686146298954485009353095494249 : Rat) / (1155 * 2 ^ 272))
def q11EdgeS000G005082F02AtanH2 : Rat := ((1979742188660063293675133899540838865741963566242794015606059357 : Rat) / (385 * 2 ^ 204))
def q11EdgeS000G005082F02AtanH3 : Rat := ((958232256071699208119544633634006607975175 : Rat) / (77 * 2 ^ 136))
def q11EdgeS000G005082F02AtanH4 : Rat := ((3246616659510485737847 : Rat) / (99 * 2 ^ 68))
def q11EdgeS000G005082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082F02AtanP1 : Rat := ((1144162488371841 : Rat) / (1 * 2 ^ 68))
def q11EdgeS000G005082F02AtanP2 : Rat := ((1309107799797243191539081729281 : Rat) / (1 * 2 ^ 136))
def q11EdgeS000G005082F02AtanP3 : Rat := ((1497832037762999618956823006194575100425576321 : Rat) / (1 * 2 ^ 204))
def q11EdgeS000G005082F02AtanP4 : Rat := ((1713763231489978961122522116655748482452174262186593372776961 : Rat) / (1 * 2 ^ 272))
def q11EdgeS000G005082F02AtanP5 : Rat := ((1960823603421741708986065444710627169564094216296475923466524233165725955201 : Rat) / (1 * 2 ^ 340))
def q11EdgeS000G005082F02AtanP6 : Rat := ((2243500813349259916566812455362025183395496231342068395707453855188904962613529404995895041 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS000G005082F02AtanH6_exact : hsum (-q11EdgeS000G005082F02AtanDown ^ 2) 6 0 = q11EdgeS000G005082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G005082F02AtanDown = N3.frac (33825471) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33825471 : Int) * (33825471 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1144162488371841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F02AtanDown ^ 2) = (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) := pow_two q11EdgeS000G005082F02AtanDown
  have hBridge8 : (q11EdgeS000G005082F02AtanDown ^ 2) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F02AtanDown ^ 2)) = N3.frac (-1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G005082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G005082F02AtanH5_exact : hsum (-q11EdgeS000G005082F02AtanDown ^ 2) 5 1 = q11EdgeS000G005082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G005082F02AtanDown = N3.frac (33825471) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33825471 : Int) * (33825471 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1144162488371841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F02AtanDown ^ 2) = (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) := pow_two q11EdgeS000G005082F02AtanDown
  have hBridge8 : (q11EdgeS000G005082F02AtanDown ^ 2) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F02AtanDown ^ 2)) = N3.frac (-1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1144162488371841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F02AtanDown ^ 2)) * q11EdgeS000G005082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082F02AtanDown ^ 2)) * q11EdgeS000G005082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082F02AtanDown ^ 2)) * q11EdgeS000G005082F02AtanH6)) = q11EdgeS000G005082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F02AtanDown ^ 2) 5 0 q11EdgeS000G005082F02AtanH6 q11EdgeS000G005082F02AtanH5 q11EdgeS000G005082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_18196b605258d0d4 : q11EdgeS000G005082F02AtanH4 = N3.frac (3246616659510485737847) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS000G005082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F02AtanH4_exact : hsum (-q11EdgeS000G005082F02AtanDown ^ 2) 4 2 = q11EdgeS000G005082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G005082F02AtanDown = N3.frac (33825471) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33825471 : Int) * (33825471 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1144162488371841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F02AtanDown ^ 2) = (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) := pow_two q11EdgeS000G005082F02AtanDown
  have hBridge8 : (q11EdgeS000G005082F02AtanDown ^ 2) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F02AtanDown ^ 2)) = N3.frac (-1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F02AtanH4 = N3.frac (3246616659510485737847) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_18196b605258d0d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1144162488371841 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-1144162488371841 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F02AtanDown ^ 2)) * q11EdgeS000G005082F02AtanH5) = N3.frac (-1144162488371841) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-1144162488371841 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3246616659510485737847 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082F02AtanDown ^ 2)) * q11EdgeS000G005082F02AtanH5)) = N3.frac (3246616659510485737847) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3246616659510485737847 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3246616659510485737847 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082F02AtanDown ^ 2)) * q11EdgeS000G005082F02AtanH5)) = q11EdgeS000G005082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F02AtanDown ^ 2) 4 1 q11EdgeS000G005082F02AtanH5 q11EdgeS000G005082F02AtanH4 q11EdgeS000G005082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5b27aea8dbc0d5ec : q11EdgeS000G005082F02AtanH3 = N3.frac (958232256071699208119544633634006607975175) (((77 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS000G005082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F02AtanH3_exact : hsum (-q11EdgeS000G005082F02AtanDown ^ 2) 3 3 = q11EdgeS000G005082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G005082F02AtanDown = N3.frac (33825471) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33825471 : Int) * (33825471 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1144162488371841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F02AtanDown ^ 2) = (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) := pow_two q11EdgeS000G005082F02AtanDown
  have hBridge8 : (q11EdgeS000G005082F02AtanDown ^ 2) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F02AtanDown ^ 2)) = N3.frac (-1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F02AtanH3 = N3.frac (958232256071699208119544633634006607975175) (((77 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_5b27aea8dbc0d5ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F02AtanH4 = N3.frac (3246616659510485737847) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_18196b605258d0d4
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1144162488371841 : Int) * (3246616659510485737847 : Int) * (((11 * 2 ^ 136 : Nat) : Int) : Int) = (-412739666214999045465841978953640703 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F02AtanDown ^ 2)) * q11EdgeS000G005082F02AtanH4) = N3.frac (-412739666214999045465841978953640703) (((11 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 136 : Nat) : Int) + (-412739666214999045465841978953640703 : Int) * 7) * (((77 * 2 ^ 136 : Nat) : Int) : Int) = (958232256071699208119544633634006607975175 : Int) * 7 * ((11 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082F02AtanDown ^ 2)) * q11EdgeS000G005082F02AtanH4)) = N3.frac (958232256071699208119544633634006607975175) (((77 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (958232256071699208119544633634006607975175 : Int) * ((77 * 2 ^ 136 : Nat) : Int) = (958232256071699208119544633634006607975175 : Int) * ((77 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082F02AtanDown ^ 2)) * q11EdgeS000G005082F02AtanH4)) = q11EdgeS000G005082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F02AtanDown ^ 2) 3 2 q11EdgeS000G005082F02AtanH4 q11EdgeS000G005082F02AtanH3 q11EdgeS000G005082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2452c4f0e5bbe871 : q11EdgeS000G005082F02AtanH2 = N3.frac (1979742188660063293675133899540838865741963566242794015606059357) (((385 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS000G005082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F02AtanH2_exact : hsum (-q11EdgeS000G005082F02AtanDown ^ 2) 2 4 = q11EdgeS000G005082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G005082F02AtanDown = N3.frac (33825471) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33825471 : Int) * (33825471 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1144162488371841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F02AtanDown ^ 2) = (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) := pow_two q11EdgeS000G005082F02AtanDown
  have hBridge8 : (q11EdgeS000G005082F02AtanDown ^ 2) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F02AtanDown ^ 2)) = N3.frac (-1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F02AtanH2 = N3.frac (1979742188660063293675133899540838865741963566242794015606059357) (((385 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_2452c4f0e5bbe871
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F02AtanH3 = N3.frac (958232256071699208119544633634006607975175) (((77 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_5b27aea8dbc0d5ec
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1144162488371841 : Int) * (958232256071699208119544633634006607975175 : Int) * (((77 * 2 ^ 204 : Nat) : Int) : Int) = (-1096373402545158512679644694692113078104419521351497047175 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((77 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F02AtanDown ^ 2)) * q11EdgeS000G005082F02AtanH3) = N3.frac (-1096373402545158512679644694692113078104419521351497047175) (((77 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 204 : Nat) : Int) + (-1096373402545158512679644694692113078104419521351497047175 : Int) * 5) * (((385 * 2 ^ 204 : Nat) : Int) : Int) = (1979742188660063293675133899540838865741963566242794015606059357 : Int) * 5 * ((77 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082F02AtanDown ^ 2)) * q11EdgeS000G005082F02AtanH3)) = N3.frac (1979742188660063293675133899540838865741963566242794015606059357) (((385 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (1979742188660063293675133899540838865741963566242794015606059357 : Int) * ((385 * 2 ^ 204 : Nat) : Int) = (1979742188660063293675133899540838865741963566242794015606059357 : Int) * ((385 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082F02AtanDown ^ 2)) * q11EdgeS000G005082F02AtanH3)) = q11EdgeS000G005082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F02AtanDown ^ 2) 2 3 q11EdgeS000G005082F02AtanH3 q11EdgeS000G005082F02AtanH2 q11EdgeS000G005082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fcd5633584fbd35b : q11EdgeS000G005082F02AtanH1 = N3.frac (2921585093258603624524313501221423484961526439529062799686146298954485009353095494249) (((1155 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS000G005082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F02AtanH1_exact : hsum (-q11EdgeS000G005082F02AtanDown ^ 2) 1 5 = q11EdgeS000G005082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G005082F02AtanDown = N3.frac (33825471) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33825471 : Int) * (33825471 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1144162488371841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F02AtanDown ^ 2) = (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) := pow_two q11EdgeS000G005082F02AtanDown
  have hBridge8 : (q11EdgeS000G005082F02AtanDown ^ 2) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F02AtanDown ^ 2)) = N3.frac (-1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F02AtanH1 = N3.frac (2921585093258603624524313501221423484961526439529062799686146298954485009353095494249) (((1155 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_fcd5633584fbd35b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F02AtanH2 = N3.frac (1979742188660063293675133899540838865741963566242794015606059357) (((385 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_2452c4f0e5bbe871
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1144162488371841 : Int) * (1979742188660063293675133899540838865741963566242794015606059357 : Int) * (((385 * 2 ^ 272 : Nat) : Int) : Int) = (-2265146748912012719502362461415243718573588064634065487402626471337772933366237 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((385 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F02AtanDown ^ 2)) * q11EdgeS000G005082F02AtanH2) = N3.frac (-2265146748912012719502362461415243718573588064634065487402626471337772933366237) (((385 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 272 : Nat) : Int) + (-2265146748912012719502362461415243718573588064634065487402626471337772933366237 : Int) * 3) * (((1155 * 2 ^ 272 : Nat) : Int) : Int) = (2921585093258603624524313501221423484961526439529062799686146298954485009353095494249 : Int) * 3 * ((385 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082F02AtanDown ^ 2)) * q11EdgeS000G005082F02AtanH2)) = N3.frac (2921585093258603624524313501221423484961526439529062799686146298954485009353095494249) (((1155 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (2921585093258603624524313501221423484961526439529062799686146298954485009353095494249 : Int) * ((1155 * 2 ^ 272 : Nat) : Int) = (2921585093258603624524313501221423484961526439529062799686146298954485009353095494249 : Int) * ((1155 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082F02AtanDown ^ 2)) * q11EdgeS000G005082F02AtanH2)) = q11EdgeS000G005082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F02AtanDown ^ 2) 1 4 q11EdgeS000G005082F02AtanH2 q11EdgeS000G005082F02AtanH1 q11EdgeS000G005082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_03d0ab901be8f544 : q11EdgeS000G005082F02AtanH0 = N3.frac (862300611482431190117590910042590248330103495473338270625497804513390189787130960746413980112931009892957) (((385 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS000G005082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F02AtanH0_exact : hsum (-q11EdgeS000G005082F02AtanDown ^ 2) 0 6 = q11EdgeS000G005082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G005082F02AtanDown = N3.frac (33825471) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33825471 : Int) * (33825471 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1144162488371841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F02AtanDown ^ 2) = (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) := pow_two q11EdgeS000G005082F02AtanDown
  have hBridge8 : (q11EdgeS000G005082F02AtanDown ^ 2) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F02AtanDown ^ 2)) = N3.frac (-1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F02AtanH0 = N3.frac (862300611482431190117590910042590248330103495473338270625497804513390189787130960746413980112931009892957) (((385 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_03d0ab901be8f544
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F02AtanH1 = N3.frac (2921585093258603624524313501221423484961526439529062799686146298954485009353095494249) (((1155 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_fcd5633584fbd35b
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1144162488371841 : Int) * (2921585093258603624524313501221423484961526439529062799686146298954485009353095494249 : Int) * (((385 * 2 ^ 340 : Nat) : Int) : Int) = (-1114256023430947024367976260798746730020962001800310997999357669680617231003225223854796637729680803 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1155 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F02AtanDown ^ 2)) * q11EdgeS000G005082F02AtanH1) = N3.frac (-1114256023430947024367976260798746730020962001800310997999357669680617231003225223854796637729680803) (((385 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 340 : Nat) : Int) + (-1114256023430947024367976260798746730020962001800310997999357669680617231003225223854796637729680803 : Int) * 1) * (((385 * 2 ^ 340 : Nat) : Int) : Int) = (862300611482431190117590910042590248330103495473338270625497804513390189787130960746413980112931009892957 : Int) * 1 * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082F02AtanDown ^ 2)) * q11EdgeS000G005082F02AtanH1)) = N3.frac (862300611482431190117590910042590248330103495473338270625497804513390189787130960746413980112931009892957) (((385 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (862300611482431190117590910042590248330103495473338270625497804513390189787130960746413980112931009892957 : Int) * ((385 * 2 ^ 340 : Nat) : Int) = (862300611482431190117590910042590248330103495473338270625497804513390189787130960746413980112931009892957 : Int) * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082F02AtanDown ^ 2)) * q11EdgeS000G005082F02AtanH1)) = q11EdgeS000G005082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F02AtanDown ^ 2) 0 5 q11EdgeS000G005082F02AtanH1 q11EdgeS000G005082F02AtanH0 q11EdgeS000G005082F02AtanH1_exact hBridge33
theorem q11EdgeS000G005082F02AtanP0_exact : (q11EdgeS000G005082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G005082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G005082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_931c18953625192f : q11EdgeS000G005082F02AtanP1 = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS000G005082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F02AtanP1_exact : (q11EdgeS000G005082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G005082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G005082F02AtanP1 = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_931c18953625192f
  have hBridge2 : q11EdgeS000G005082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082F02AtanDown = N3.frac (33825471) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33825471 : Int) * (33825471 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1144162488371841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F02AtanDown ^ 2) = (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) := pow_two q11EdgeS000G005082F02AtanDown
  have hBridge10 : (q11EdgeS000G005082F02AtanDown ^ 2) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1144162488371841 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1144162488371841 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F02AtanP0 * (q11EdgeS000G005082F02AtanDown ^ 2)) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1144162488371841 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (1144162488371841 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F02AtanP0 * (q11EdgeS000G005082F02AtanDown ^ 2)) = q11EdgeS000G005082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F02AtanDown ^ 2) 0 q11EdgeS000G005082F02AtanP0 q11EdgeS000G005082F02AtanP1 q11EdgeS000G005082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d7f4e4ba9c08e9d1 : q11EdgeS000G005082F02AtanP2 = N3.frac (1309107799797243191539081729281) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS000G005082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F02AtanP2_exact : (q11EdgeS000G005082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G005082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G005082F02AtanP2 = N3.frac (1309107799797243191539081729281) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_d7f4e4ba9c08e9d1
  have hBridge2 : q11EdgeS000G005082F02AtanP1 = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_931c18953625192f
  have hBridge3 : q11EdgeS000G005082F02AtanDown = N3.frac (33825471) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33825471 : Int) * (33825471 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1144162488371841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F02AtanDown ^ 2) = (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) := pow_two q11EdgeS000G005082F02AtanDown
  have hBridge10 : (q11EdgeS000G005082F02AtanDown ^ 2) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1144162488371841 : Int) * (1144162488371841 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (1309107799797243191539081729281 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F02AtanP1 * (q11EdgeS000G005082F02AtanDown ^ 2)) = N3.frac (1309107799797243191539081729281) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1309107799797243191539081729281 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (1309107799797243191539081729281 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F02AtanP1 * (q11EdgeS000G005082F02AtanDown ^ 2)) = q11EdgeS000G005082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F02AtanDown ^ 2) 1 q11EdgeS000G005082F02AtanP1 q11EdgeS000G005082F02AtanP2 q11EdgeS000G005082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e3569cfa56b5c10b : q11EdgeS000G005082F02AtanP3 = N3.frac (1497832037762999618956823006194575100425576321) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS000G005082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F02AtanP3_exact : (q11EdgeS000G005082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G005082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G005082F02AtanP3 = N3.frac (1497832037762999618956823006194575100425576321) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_e3569cfa56b5c10b
  have hBridge2 : q11EdgeS000G005082F02AtanP2 = N3.frac (1309107799797243191539081729281) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_d7f4e4ba9c08e9d1
  have hBridge3 : q11EdgeS000G005082F02AtanDown = N3.frac (33825471) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33825471 : Int) * (33825471 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1144162488371841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F02AtanDown ^ 2) = (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) := pow_two q11EdgeS000G005082F02AtanDown
  have hBridge10 : (q11EdgeS000G005082F02AtanDown ^ 2) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1309107799797243191539081729281 : Int) * (1144162488371841 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (1497832037762999618956823006194575100425576321 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F02AtanP2 * (q11EdgeS000G005082F02AtanDown ^ 2)) = N3.frac (1497832037762999618956823006194575100425576321) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1497832037762999618956823006194575100425576321 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (1497832037762999618956823006194575100425576321 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F02AtanP2 * (q11EdgeS000G005082F02AtanDown ^ 2)) = q11EdgeS000G005082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F02AtanDown ^ 2) 2 q11EdgeS000G005082F02AtanP2 q11EdgeS000G005082F02AtanP3 q11EdgeS000G005082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0a08a24027b953c5 : q11EdgeS000G005082F02AtanP4 = N3.frac (1713763231489978961122522116655748482452174262186593372776961) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS000G005082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F02AtanP4_exact : (q11EdgeS000G005082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G005082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G005082F02AtanP4 = N3.frac (1713763231489978961122522116655748482452174262186593372776961) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_0a08a24027b953c5
  have hBridge2 : q11EdgeS000G005082F02AtanP3 = N3.frac (1497832037762999618956823006194575100425576321) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_e3569cfa56b5c10b
  have hBridge3 : q11EdgeS000G005082F02AtanDown = N3.frac (33825471) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33825471 : Int) * (33825471 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1144162488371841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F02AtanDown ^ 2) = (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) := pow_two q11EdgeS000G005082F02AtanDown
  have hBridge10 : (q11EdgeS000G005082F02AtanDown ^ 2) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1497832037762999618956823006194575100425576321 : Int) * (1144162488371841 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (1713763231489978961122522116655748482452174262186593372776961 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F02AtanP3 * (q11EdgeS000G005082F02AtanDown ^ 2)) = N3.frac (1713763231489978961122522116655748482452174262186593372776961) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1713763231489978961122522116655748482452174262186593372776961 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (1713763231489978961122522116655748482452174262186593372776961 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F02AtanP3 * (q11EdgeS000G005082F02AtanDown ^ 2)) = q11EdgeS000G005082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F02AtanDown ^ 2) 3 q11EdgeS000G005082F02AtanP3 q11EdgeS000G005082F02AtanP4 q11EdgeS000G005082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_14ef2e1f09e60f69 : q11EdgeS000G005082F02AtanP5 = N3.frac (1960823603421741708986065444710627169564094216296475923466524233165725955201) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS000G005082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F02AtanP5_exact : (q11EdgeS000G005082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G005082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G005082F02AtanP5 = N3.frac (1960823603421741708986065444710627169564094216296475923466524233165725955201) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_14ef2e1f09e60f69
  have hBridge2 : q11EdgeS000G005082F02AtanP4 = N3.frac (1713763231489978961122522116655748482452174262186593372776961) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_0a08a24027b953c5
  have hBridge3 : q11EdgeS000G005082F02AtanDown = N3.frac (33825471) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33825471 : Int) * (33825471 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1144162488371841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F02AtanDown ^ 2) = (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) := pow_two q11EdgeS000G005082F02AtanDown
  have hBridge10 : (q11EdgeS000G005082F02AtanDown ^ 2) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1713763231489978961122522116655748482452174262186593372776961 : Int) * (1144162488371841 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (1960823603421741708986065444710627169564094216296475923466524233165725955201 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F02AtanP4 * (q11EdgeS000G005082F02AtanDown ^ 2)) = N3.frac (1960823603421741708986065444710627169564094216296475923466524233165725955201) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1960823603421741708986065444710627169564094216296475923466524233165725955201 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (1960823603421741708986065444710627169564094216296475923466524233165725955201 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F02AtanP4 * (q11EdgeS000G005082F02AtanDown ^ 2)) = q11EdgeS000G005082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F02AtanDown ^ 2) 4 q11EdgeS000G005082F02AtanP4 q11EdgeS000G005082F02AtanP5 q11EdgeS000G005082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c0d35274ad1cec3e : q11EdgeS000G005082F02AtanP6 = N3.frac (2243500813349259916566812455362025183395496231342068395707453855188904962613529404995895041) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS000G005082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F02AtanP6_exact : (q11EdgeS000G005082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G005082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G005082F02AtanP6 = N3.frac (2243500813349259916566812455362025183395496231342068395707453855188904962613529404995895041) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_c0d35274ad1cec3e
  have hBridge2 : q11EdgeS000G005082F02AtanP5 = N3.frac (1960823603421741708986065444710627169564094216296475923466524233165725955201) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_14ef2e1f09e60f69
  have hBridge3 : q11EdgeS000G005082F02AtanDown = N3.frac (33825471) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33825471 : Int) * (33825471 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1144162488371841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F02AtanDown ^ 2) = (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanDown) := pow_two q11EdgeS000G005082F02AtanDown
  have hBridge10 : (q11EdgeS000G005082F02AtanDown ^ 2) = N3.frac (1144162488371841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1960823603421741708986065444710627169564094216296475923466524233165725955201 : Int) * (1144162488371841 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (2243500813349259916566812455362025183395496231342068395707453855188904962613529404995895041 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F02AtanP5 * (q11EdgeS000G005082F02AtanDown ^ 2)) = N3.frac (2243500813349259916566812455362025183395496231342068395707453855188904962613529404995895041) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2243500813349259916566812455362025183395496231342068395707453855188904962613529404995895041 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (2243500813349259916566812455362025183395496231342068395707453855188904962613529404995895041 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F02AtanP5 * (q11EdgeS000G005082F02AtanDown ^ 2)) = q11EdgeS000G005082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F02AtanDown ^ 2) 5 q11EdgeS000G005082F02AtanP5 q11EdgeS000G005082F02AtanP6 q11EdgeS000G005082F02AtanP5_exact hBridge19
def q11EdgeS000G005082F02AtanSeries : QI := ⟨((111914305541445715044155418348398455229956572679729539229028214520380504287965720462215704469909364170017621900252761069459638167698881 : Rat) / (5005 * 2 ^ 442)), ((111914305593142357603455328313310015486810079728599467257182658138222858110719749835220576431028608291174318958417326750999220844855871 : Rat) / (5005 * 2 ^ 442))⟩
def q11EdgeS000G005082F02AtanShifted : QI := ⟨((111914305541445715044155418348398455229956572679729539229028214520380504287965720462215704469909364170017621900252761069459638167698881 : Rat) / (5005 * 2 ^ 442)), ((111914305593142357603455328313310015486810079728599467257182658138222858110719749835220576431028608291174318958417326750999220844855871 : Rat) / (5005 * 2 ^ 442))⟩
def q11EdgeS000G005082F02AtanPositive : QI := ⟨((1700855509612756210553862001584173237924309136483508022886066742827291022683096011200401153136475823020893278932784193423089709381167005367812309534717 : Rat) / (95462799072265625 * 2 ^ 442)), ((1700855509613742245764347559293286568256479698257143466593175764801718140121174101783000736401824917487755945437117947435607821860178677644901280495619 : Rat) / (95462799072265625 * 2 ^ 442))⟩
def q11EdgeS000G005082F02AtanValue : QI := ⟨((1724943998831 : Rat) / 1099511627776), ((1724943998833 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4bdbde0a61b810a7 : q11EdgeS000G005082F02AtanSeries.lo = N3.frac (111914305541445715044155418348398455229956572679729539229028214520380504287965720462215704469909364170017621900252761069459638167698881) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G005082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_616a7dd2188387d1 : q11EdgeS000G005082F02AtanSeries.hi = N3.frac (111914305593142357603455328313310015486810079728599467257182658138222858110719749835220576431028608291174318958417326750999220844855871) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G005082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F02AtanSeries_exact : atser q11EdgeS000G005082F02AtanRatio = q11EdgeS000G005082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G005082F02AtanRatio q11EdgeS000G005082F02AtanDown q11EdgeS000G005082F02AtanUp q11EdgeS000G005082F02AtanH0 q11EdgeS000G005082F02AtanP6 q11EdgeS000G005082F02AtanSeries
    q11EdgeS000G005082F02AtanDown_exact q11EdgeS000G005082F02AtanUp_exact q11EdgeS000G005082F02AtanH0_exact q11EdgeS000G005082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F02AtanDown = N3.frac (33825471) (17179869184) := rfl
  have hBridge5 : q11EdgeS000G005082F02AtanUp = N3.frac (2164830145) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G005082F02AtanH0 = N3.frac (862300611482431190117590910042590248330103495473338270625497804513390189787130960746413980112931009892957) (((385 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_03d0ab901be8f544
  have hBridge7 : q11EdgeS000G005082F02AtanP6 = N3.frac (2243500813349259916566812455362025183395496231342068395707453855188904962613529404995895041) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_c0d35274ad1cec3e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt10 : (0 : Int) * 17179869184 ≤ (33825471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33825471 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G005082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (33825471 : Int) * (862300611482431190117590910042590248330103495473338270625497804513390189787130960746413980112931009892957 : Int) * (((385 * 2 ^ 374 : Nat) : Int) : Int) = (29167724326981243230818057917509245209772714213132034946232927847131348976329094485929964438304524600134930107747 : Int) * 17179869184 * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanH0) = N3.frac (29167724326981243230818057917509245209772714213132034946232927847131348976329094485929964438304524600134930107747) (((385 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33825471 : Int) * (2243500813349259916566812455362025183395496231342068395707453855188904962613529404995895041 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (75887471700421804179293134271286977342214039303870425599019004862530504334640023096335902828389311 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanP6) = N3.frac (75887471700421804179293134271286977342214039303870425599019004862530504334640023096335902828389311) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (75887471700421804179293134271286977342214039303870425599019004862530504334640023096335902828389311 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (75887471700421804179293134271286977342214039303870425599019004862530504334640023096335902828389311 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanP6) / (13 : Rat)) = N3.frac (75887471700421804179293134271286977342214039303870425599019004862530504334640023096335902828389311) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((29167724326981243230818057917509245209772714213132034946232927847131348976329094485929964438304524600134930107747 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (75887471700421804179293134271286977342214039303870425599019004862530504334640023096335902828389311 : Int) * ((385 * 2 ^ 374 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (111914305541445715044155418348398455229956572679729539229028214520380504287965720462215704469909364170017621900252761069459638167698881 : Int) * ((385 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanH0) - ((q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanP6) / (13 : Rat))) = N3.frac (111914305541445715044155418348398455229956572679729539229028214520380504287965720462215704469909364170017621900252761069459638167698881) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((29167724326981243230818057917509245209772714213132034946232927847131348976329094485929964438304524600134930107747 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (75887471700421804179293134271286977342214039303870425599019004862530504334640023096335902828389311 : Int) * ((385 * 2 ^ 374 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (111914305541445715044155418348398513663309782004518757284741603411353057792775984442443415714543108318505959573070545248104816027468351 : Int) * ((385 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanH0) + ((q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanP6) / (13 : Rat))) = N3.frac (111914305541445715044155418348398513663309782004518757284741603411353057792775984442443415714543108318505959573070545248104816027468351) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2164830145 : Int) * 17179869184 - (33825471 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge43 : (q11EdgeS000G005082F02AtanUp - q11EdgeS000G005082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((111914305541445715044155418348398513663309782004518757284741603411353057792775984442443415714543108318505959573070545248104816027468351 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 442 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (111914305593142357603455328313310015486810079728599467257182658138222858110719749835220576431028608291174318958417326750999220844855871 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanH0) + ((q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G005082F02AtanUp - q11EdgeS000G005082F02AtanDown)) = N3.frac (111914305593142357603455328313310015486810079728599467257182658138222858110719749835220576431028608291174318958417326750999220844855871) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G005082F02AtanSeries.lo = N3.frac (111914305541445715044155418348398455229956572679729539229028214520380504287965720462215704469909364170017621900252761069459638167698881) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_4bdbde0a61b810a7
  have hBridge52 : q11EdgeS000G005082F02AtanSeries.hi = N3.frac (111914305593142357603455328313310015486810079728599467257182658138222858110719749835220576431028608291174318958417326750999220844855871) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_616a7dd2188387d1
  have hInt53 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (111914305541445715044155418348398455229956572679729539229028214520380504287965720462215704469909364170017621900252761069459638167698881 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (111914305541445715044155418348398455229956572679729539229028214520380504287965720462215704469909364170017621900252761069459638167698881 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanH0) - ((q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanP6) / (13 : Rat))) = q11EdgeS000G005082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (111914305593142357603455328313310015486810079728599467257182658138222858110719749835220576431028608291174318958417326750999220844855871 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (111914305593142357603455328313310015486810079728599467257182658138222858110719749835220576431028608291174318958417326750999220844855871 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanH0) + ((q11EdgeS000G005082F02AtanDown * q11EdgeS000G005082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G005082F02AtanUp - q11EdgeS000G005082F02AtanDown)) = q11EdgeS000G005082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b0dd02e7ab97b591 : q11EdgeS000G005082F02AtanShifted.lo = N3.frac (111914305541445715044155418348398455229956572679729539229028214520380504287965720462215704469909364170017621900252761069459638167698881) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G005082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_904ace6b5ebe6562 : q11EdgeS000G005082F02AtanShifted.hi = N3.frac (111914305593142357603455328313310015486810079728599467257182658138222858110719749835220576431028608291174318958417326750999220844855871) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G005082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F02AtanShifted_exact : atanS q11EdgeS000G005082F02AtanReduced = q11EdgeS000G005082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G005082F02AtanReduced q11EdgeS000G005082F02AtanRatio q11EdgeS000G005082F02AtanIndex q11EdgeS000G005082F02AtanSeries q11EdgeS000G005082F02AtanShifted
    q11EdgeS000G005082F02AtanIndex_exact q11EdgeS000G005082F02AtanRatio_exact q11EdgeS000G005082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F02AtanSeries.lo = N3.frac (111914305541445715044155418348398455229956572679729539229028214520380504287965720462215704469909364170017621900252761069459638167698881) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_4bdbde0a61b810a7
  have hBridge5 : q11EdgeS000G005082F02AtanSeries.hi = N3.frac (111914305593142357603455328313310015486810079728599467257182658138222858110719749835220576431028608291174318958417326750999220844855871) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_616a7dd2188387d1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) + (111914305541445715044155418348398455229956572679729539229028214520380504287965720462215704469909364170017621900252761069459638167698881 : Int) * 1) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (111914305541445715044155418348398455229956572679729539229028214520380504287965720462215704469909364170017621900252761069459638167698881 : Int) * 1 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G005082F02AtanSeries.lo) = N3.frac (111914305541445715044155418348398455229956572679729539229028214520380504287965720462215704469909364170017621900252761069459638167698881) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) + (111914305593142357603455328313310015486810079728599467257182658138222858110719749835220576431028608291174318958417326750999220844855871 : Int) * 1) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (111914305593142357603455328313310015486810079728599467257182658138222858110719749835220576431028608291174318958417326750999220844855871 : Int) * 1 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G005082F02AtanSeries.hi) = N3.frac (111914305593142357603455328313310015486810079728599467257182658138222858110719749835220576431028608291174318958417326750999220844855871) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G005082F02AtanShifted.lo = N3.frac (111914305541445715044155418348398455229956572679729539229028214520380504287965720462215704469909364170017621900252761069459638167698881) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_b0dd02e7ab97b591
  have hBridge17 : q11EdgeS000G005082F02AtanShifted.hi = N3.frac (111914305593142357603455328313310015486810079728599467257182658138222858110719749835220576431028608291174318958417326750999220844855871) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_904ace6b5ebe6562
  have hInt18 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (111914305541445715044155418348398455229956572679729539229028214520380504287965720462215704469909364170017621900252761069459638167698881 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (111914305541445715044155418348398455229956572679729539229028214520380504287965720462215704469909364170017621900252761069459638167698881 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G005082F02AtanSeries.lo) = q11EdgeS000G005082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (111914305593142357603455328313310015486810079728599467257182658138222858110719749835220576431028608291174318958417326750999220844855871 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (111914305593142357603455328313310015486810079728599467257182658138222858110719749835220576431028608291174318958417326750999220844855871 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G005082F02AtanSeries.hi) = q11EdgeS000G005082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G005082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_af1ac22590e3a45a : q11EdgeS000G005082F02AtanPositive.lo = N3.frac (1700855509612756210553862001584173237924309136483508022886066742827291022683096011200401153136475823020893278932784193423089709381167005367812309534717) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G005082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36305fc63ecc7e9c : q11EdgeS000G005082F02AtanPositive.hi = N3.frac (1700855509613742245764347559293286568256479698257143466593175764801718140121174101783000736401824917487755945437117947435607821860178677644901280495619) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G005082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F02AtanPositive_exact : atanP q11EdgeS000G005082F02AtanMagnitude = q11EdgeS000G005082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G005082F02AtanMagnitude q11EdgeS000G005082F02AtanReduced q11EdgeS000G005082F02AtanShifted q11EdgeS000G005082F02AtanPositive
    q11EdgeS000G005082F02AtanReduced_exact q11EdgeS000G005082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F02AtanMagnitude = N3.frac (383315766865627620269) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (1 : Int) * 754711006250000000 < (383315766865627620269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382561055859377620268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G005082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G005082F02AtanShifted.lo = N3.frac (111914305541445715044155418348398455229956572679729539229028214520380504287965720462215704469909364170017621900252761069459638167698881) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_b0dd02e7ab97b591
  have hBridge24 : q11EdgeS000G005082F02AtanShifted.hi = N3.frac (111914305593142357603455328313310015486810079728599467257182658138222858110719749835220576431028608291174318958417326750999220844855871) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_904ace6b5ebe6562
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) - (111914305593142357603455328313310015486810079728599467257182658138222858110719749835220576431028608291174318958417326750999220844855871 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) = (1700855509612756210553862001584173237924309136483508022886066742827291022683096011200401153136475823020893278932784193423089709381167005367812309534717 : Int) * 100000000000000000000 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082F02AtanShifted.hi) = N3.frac (1700855509612756210553862001584173237924309136483508022886066742827291022683096011200401153136475823020893278932784193423089709381167005367812309534717) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) - (111914305541445715044155418348398455229956572679729539229028214520380504287965720462215704469909364170017621900252761069459638167698881 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) = (1700855509613742245764347559293286568256479698257143466593175764801718140121174101783000736401824917487755945437117947435607821860178677644901280495619 : Int) * 200000000000000000000 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082F02AtanShifted.lo) = N3.frac (1700855509613742245764347559293286568256479698257143466593175764801718140121174101783000736401824917487755945437117947435607821860178677644901280495619) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G005082F02AtanPositive.lo = N3.frac (1700855509612756210553862001584173237924309136483508022886066742827291022683096011200401153136475823020893278932784193423089709381167005367812309534717) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_af1ac22590e3a45a
  have hBridge46 : q11EdgeS000G005082F02AtanPositive.hi = N3.frac (1700855509613742245764347559293286568256479698257143466593175764801718140121174101783000736401824917487755945437117947435607821860178677644901280495619) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_36305fc63ecc7e9c
  have hInt47 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (1700855509612756210553862001584173237924309136483508022886066742827291022683096011200401153136475823020893278932784193423089709381167005367812309534717 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) = (1700855509612756210553862001584173237924309136483508022886066742827291022683096011200401153136475823020893278932784193423089709381167005367812309534717 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082F02AtanShifted.hi) = q11EdgeS000G005082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (1700855509613742245764347559293286568256479698257143466593175764801718140121174101783000736401824917487755945437117947435607821860178677644901280495619 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) = (1700855509613742245764347559293286568256479698257143466593175764801718140121174101783000736401824917487755945437117947435607821860178677644901280495619 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082F02AtanShifted.lo) = q11EdgeS000G005082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G005082F02AtanValue_exact : atanI q11EdgeS000G005082F02AtanArgument = q11EdgeS000G005082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G005082F02AtanArgument q11EdgeS000G005082F02AtanMagnitude q11EdgeS000G005082F02AtanPositive q11EdgeS000G005082F02AtanValue
    q11EdgeS000G005082F02AtanMagnitude_exact q11EdgeS000G005082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F02AtanArgument = N3.frac (383315766865627620269) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (0 : Int) * 754711006250000000 ≤ (383315766865627620269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383315766865627620269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G005082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082F02AtanPositive.lo = N3.frac (1700855509612756210553862001584173237924309136483508022886066742827291022683096011200401153136475823020893278932784193423089709381167005367812309534717) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_af1ac22590e3a45a
  have hBridge10 : q11EdgeS000G005082F02AtanPositive.hi = N3.frac (1700855509613742245764347559293286568256479698257143466593175764801718140121174101783000736401824917487755945437117947435607821860178677644901280495619) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_36305fc63ecc7e9c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1724943998831 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) ≤ (1700855509612756210553862001584173237924309136483508022886066742827291022683096011200401153136475823020893278932784193423089709381167005367812309534717 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 201831359575160388624317012586071832438404458205060685765420044415856672615507485602875156977480971119121372552294571166181800604242052566653853499392 rfl
  have hInt13 : (1700855509612756210553862001584173237924309136483508022886066742827291022683096011200401153136475823020893278932784193423089709381167005367812309534717 : Int) * 1099511627776 < ((1724943998831 : Int)+1) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 882325813790048859203023846135501131288108632596186342260224510347907362194426595906114835409332981097866362671285497349756922826157947433346146500607 rfl
  have hBridge14 : (rdn q11EdgeS000G005082F02AtanPositive.lo) = N3.frac (1724943998831) 1099511627776 := root129_rdn_cert (1724943998831 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1724943998833 : Int)-1) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) < (1700855509613742245764347559293286568256479698257143466593175764801718140121174101783000736401824917487755945437117947435607821860178677644901280495619 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 201831365535377480883359497049748023710159719015270191937488829068848899281617381797117358738432358925971270013275835131425498259789024564806726713343 rfl
  have hInt17 : (1700855509613742245764347559293286568256479698257143466593175764801718140121174101783000736401824917487755945437117947435607821860178677644901280495619 : Int) * 1099511627776 ≤ (1724943998833 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 882325807829831766943981361671824940016353371785976836088155725694915135528316699711872633648381593291016465210304233384513225170610975435193273286656 rfl
  have hBridge18 : (rup q11EdgeS000G005082F02AtanPositive.hi) = N3.frac (1724943998833) 1099511627776 := root129_rup_cert (1724943998833 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G005082F02AtanValue.lo = N3.frac (1724943998831) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G005082F02AtanValue.hi = N3.frac (1724943998833) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724943998831 : Int) * 1099511627776 = (1724943998831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G005082F02AtanPositive.lo) = q11EdgeS000G005082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724943998833 : Int) * 1099511627776 = (1724943998833 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G005082F02AtanPositive.hi) = q11EdgeS000G005082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G005082F02 : EV := ⟨⟨((400293702359 : Rat) / 137438953472), ((1601174809489 : Rat) / 549755813888)⟩, ⟨((3497619365655 : Rat) / 2199023255552), ((1748809682849 : Rat) / 1099511627776)⟩, ⟨((1724943998831 : Rat) / 1099511627776), ((1724943998833 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G005082F02AtU_exact : edge q11EdgeS000G005082F02U q11EdgeS000G005082Y = q11EdgeS000G005082F02 := by
  refine q11Edge082_exact q11EdgeS000G005082F02U q11EdgeS000G005082Y q11EdgeS000G005082F02LogArgument q11EdgeS000G005082F02AtanArgument q11EdgeS000G005082F02LogValue q11EdgeS000G005082F02AtanValue q11EdgeS000G005082F02
    q11EdgeS000G005082F02LogArgument_exact q11EdgeS000G005082F02AtanArgument_exact q11EdgeS000G005082F02LogValue_exact q11EdgeS000G005082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F02U = N3.frac (383315766865627620269) (78126390273907405000) := rfl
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
  have hInt18 : (0 : Int) * 78126390273907405000 ≤ (383315766865627620269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383315766865627620269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G005082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15625278054781481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15625278054781480 rfl
  have hInt22 : (0 : Int) * 15625278054781481 ≤ (150942201250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150942201250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G005082F02LogValue.lo = N3.frac (3497619365655) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G005082F02LogValue.hi = N3.frac (1748809682849) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3497619365655 : Int) * (2199023255552 : Int) = (3497619365655 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F02LogValue.lo) = N3.frac (3497619365655) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1748809682849 : Int) * (1099511627776 : Int) = (1748809682849 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F02LogValue.hi) = N3.frac (1748809682849) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G005082F02AtanValue.lo = N3.frac (1724943998831) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G005082F02AtanValue.hi = N3.frac (1724943998833) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3497619365655 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298596110103 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F02LogValue.lo) - (1 : Rat)) = N3.frac (1298596110103) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (383315766865627620269 : Int) * (1298596110103 : Int) * (171801749084653970742900162560000 : Int) = (497772363792852444377040198477707 : Int) * 78126390273907405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F02LogValue.lo) - (1 : Rat))) = N3.frac (497772363792852444377040198477707) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (150942201250000 : Int) * (1724943998831 : Int) * (1073760931779087317143126016 : Int) = (16272927763533035421171875 : Int) * 15625278054781481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G005082Y * q11EdgeS000G005082F02AtanValue.lo) = N3.frac (16272927763533035421171875) (1073760931779087317143126016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((497772363792852444377040198477707 : Int) * 1073760931779087317143126016 + (16272927763533035421171875 : Int) * 171801749084653970742900162560000) * (171801749084653970742900162560000 : Int) = (500376032235017730044427698477707 : Int) * 171801749084653970742900162560000 * 1073760931779087317143126016 := rfl
  have hBridge57 : ((q11EdgeS000G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F02AtanValue.lo)) = N3.frac (500376032235017730044427698477707) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1748809682849 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (649298055073 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F02LogValue.hi) - (1 : Rat)) = N3.frac (649298055073) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (383315766865627620269 : Int) * (649298055073 : Int) * (85900874542326985371450081280000 : Int) = (248886181904667511176131093074637 : Int) * 78126390273907405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F02LogValue.hi) - (1 : Rat))) = N3.frac (248886181904667511176131093074637) (85900874542326985371450081280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (150942201250000 : Int) * (1724943998833 : Int) * (1073760931779087317143126016 : Int) = (16272927763551903196328125 : Int) * 15625278054781481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G005082Y * q11EdgeS000G005082F02AtanValue.hi) = N3.frac (16272927763551903196328125) (1073760931779087317143126016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((248886181904667511176131093074637 : Int) * 1073760931779087317143126016 + (16272927763551903196328125 : Int) * 85900874542326985371450081280000) * (85900874542326985371450081280000 : Int) = (250188016125751663431837343074637 : Int) * 85900874542326985371450081280000 * 1073760931779087317143126016 := rfl
  have hBridge77 : ((q11EdgeS000G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F02AtanValue.hi)) = N3.frac (250188016125751663431837343074637) (85900874542326985371450081280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171801749084653970742900162560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3202349618872 : Int) * 171801749084653970742900162560000 ≤ (500376032235017730044427698477707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35973676841465277602096985669632 rfl
  have hInt80 : (500376032235017730044427698477707 : Int) * 1099511627776 < ((3202349618872 : Int)+1) * 171801749084653970742900162560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135828072243188693140803176890367 rfl
  have hBridge81 : (rdn ((q11EdgeS000G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F02AtanValue.lo))) = N3.frac (3202349618872) 1099511627776 := root129_rdn_cert (3202349618872 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85900874542326985371450081280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3202349618978 : Int)-1) * 85900874542326985371450081280000 < (250188016125751663431837343074637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61447708270950905473408079757311 rfl
  have hInt84 : (250188016125751663431837343074637 : Int) * 1099511627776 ≤ (3202349618978 : Int) * 85900874542326985371450081280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24453166271376079898042001522688 rfl
  have hBridge85 : (rup ((q11EdgeS000G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F02AtanValue.hi))) = N3.frac (3202349618978) 1099511627776 := root129_rup_cert (3202349618978 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G005082F02.g.lo = N3.frac (400293702359) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3202349618872 : Int) * 137438953472 = (400293702359 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F02AtanValue.lo))) = q11EdgeS000G005082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G005082F02.g.hi = N3.frac (1601174809489) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3202349618978 : Int) * 549755813888 = (1601174809489 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F02AtanValue.hi))) = q11EdgeS000G005082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G005082F02.l.lo = N3.frac (3497619365655) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3497619365655 : Int) * 2199023255552 = (3497619365655 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F02LogValue.lo) = q11EdgeS000G005082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G005082F02.l.hi = N3.frac (1748809682849) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1748809682849 : Int) * 1099511627776 = (1748809682849 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F02LogValue.hi) = q11EdgeS000G005082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G005082F02.a.lo = N3.frac (1724943998831) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1724943998831 : Int) * 1099511627776 = (1724943998831 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G005082F02AtanValue.lo = q11EdgeS000G005082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G005082F02.a.hi = N3.frac (1724943998833) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1724943998833 : Int) * 1099511627776 = (1724943998833 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G005082F02AtanValue.hi = q11EdgeS000G005082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G005082F02_exact : edge (q11EdgeS000G005082X + frequencyEdge 2) q11EdgeS000G005082Y = q11EdgeS000G005082F02 := by
  rw [q11EdgeS000G005082F02U_exact]
  exact q11EdgeS000G005082F02AtU_exact

end Li2Lean.P0.Q11Data
end
