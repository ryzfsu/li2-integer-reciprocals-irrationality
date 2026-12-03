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
def q11EdgeS000G005082F00U : Rat := ((227062986317812810269 : Rat) / 78126390273907405000)
def q11EdgeS000G005082F00LogArgument : Rat := ((51558169344266202366005251339079391852361 : Rat) / 6103732857230893568861166513834025000000)
def q11EdgeS000G005082F00AtanArgument : Rat := ((227062986317812810269 : Rat) / 754711006250000000)
theorem q11EdgeS000G005082F00U_exact : q11EdgeS000G005082X + frequencyEdge 0 = q11EdgeS000G005082F00U := by
  have hBridge1 : q11EdgeS000G005082X = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187999791180859107769 : Int) * 2 + (1 : Int) * 78126390273907405000) * (78126390273907405000 : Int) = (227062986317812810269 : Int) * 78126390273907405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G005082X + frequencyEdge 0) = N3.frac (227062986317812810269) (78126390273907405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G005082F00U = N3.frac (227062986317812810269) (78126390273907405000) := rfl
  have hInt9 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (227062986317812810269 : Int) * 78126390273907405000 = (227062986317812810269 : Int) * 78126390273907405000 := rfl
  have hBridge12 : (q11EdgeS000G005082X + frequencyEdge 0) = q11EdgeS000G005082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G005082F00LogArgument_exact : q11EdgeS000G005082F00U ^ 2 + q11EdgeS000G005082Y ^ 2 = q11EdgeS000G005082F00LogArgument := by
  have hBridge1 : q11EdgeS000G005082F00U = N3.frac (227062986317812810269) (78126390273907405000) := rfl
  have hInt2 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227062986317812810269 : Int) * (227062986317812810269 : Int) * (6103732857230893568861166513834025000000 : Int) = (51557599755563247478466188839079391852361 : Int) * 78126390273907405000 * 78126390273907405000 := rfl
  have hBridge6 : (q11EdgeS000G005082F00U * q11EdgeS000G005082F00U) = N3.frac (51557599755563247478466188839079391852361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F00U ^ 2) = (q11EdgeS000G005082F00U * q11EdgeS000G005082F00U) := pow_two q11EdgeS000G005082F00U
  have hBridge8 : (q11EdgeS000G005082F00U ^ 2) = N3.frac (51557599755563247478466188839079391852361) (6103732857230893568861166513834025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((51557599755563247478466188839079391852361 : Int) * 244149314289235742754446660553361 + (22783548118195501562500000000 : Int) * 6103732857230893568861166513834025000000) * (6103732857230893568861166513834025000000 : Int) = (51558169344266202366005251339079391852361 : Int) * 6103732857230893568861166513834025000000 * 244149314289235742754446660553361 := rfl
  have hBridge21 : ((q11EdgeS000G005082F00U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = N3.frac (51558169344266202366005251339079391852361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G005082F00LogArgument = N3.frac (51558169344266202366005251339079391852361) (6103732857230893568861166513834025000000) := rfl
  have hInt23 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51558169344266202366005251339079391852361 : Int) * 6103732857230893568861166513834025000000 = (51558169344266202366005251339079391852361 : Int) * 6103732857230893568861166513834025000000 := rfl
  have hBridge26 : ((q11EdgeS000G005082F00U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = q11EdgeS000G005082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G005082F00AtanArgument_exact : q11EdgeS000G005082F00U / q11EdgeS000G005082Y = q11EdgeS000G005082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G005082F00U = N3.frac (227062986317812810269) (78126390273907405000) := rfl
  have hBridge2 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (150942201250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227062986317812810269 : Int) * 15625278054781481 * (754711006250000000 : Int) = (227062986317812810269 : Int) * 78126390273907405000 * (150942201250000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G005082F00U / q11EdgeS000G005082Y) = N3.frac (227062986317812810269) (754711006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G005082F00AtanArgument = N3.frac (227062986317812810269) (754711006250000000) := rfl
  have hInt10 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (227062986317812810269 : Int) * 754711006250000000 = (227062986317812810269 : Int) * 754711006250000000 := rfl
  have hBridge13 : (q11EdgeS000G005082F00U / q11EdgeS000G005082Y) = q11EdgeS000G005082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G005082F00LogK : Int := 3
def q11EdgeS000G005082F00LogDown : Rat := ((580472720821 : Rat) / 549755813888)
def q11EdgeS000G005082F00LogUp : Rat := ((1160945441643 : Rat) / 1099511627776)
def q11EdgeS000G005082F00LogY : Rat := ((30716906933 : Rat) / 1130228534709)
theorem q11EdgeS000G005082F00LogK_exact : logRed q11EdgeS000G005082F00LogArgument = q11EdgeS000G005082F00LogK := by
  have hBridge1 : q11EdgeS000G005082F00LogArgument = N3.frac (51558169344266202366005251339079391852361) (6103732857230893568861166513834025000000) := rfl
  have hInt2 : (6103732857230893568861166513834025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2750135523546265644213801662546950978759 : Int) * 51558169344266202366005251339079391852361 + (23230366786892425392563022629466718107719 : Int) * 6103732857230893568861166513834025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G005082F00LogArgument.num = (51558169344266202366005251339079391852361 : Int) ∧ q11EdgeS000G005082F00LogArgument.den = (6103732857230893568861166513834025000000 : Nat) := N3.canonical hInt2 (-2750135523546265644213801662546950978759) (23230366786892425392563022629466718107719) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 51558169344266202366005251339079391852361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (51558169344266202366005251339079391852361 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 51558169344266202366005251339079391852361 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6103732857230893568861166513834025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6103732857230893568861166513834025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6103732857230893568861166513834025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48829862857847148550889332110672200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51558169344266202366005251339079391852361 : Int) * 1 * (48829862857847148550889332110672200000000 : Int) = (51558169344266202366005251339079391852361 : Int) * 6103732857230893568861166513834025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G005082F00LogArgument / pow2z (3 : Int)) = N3.frac (51558169344266202366005251339079391852361) (48829862857847148550889332110672200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (48829862857847148550889332110672200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48829862857847148550889332110672199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (51558169344266202366005251339079391852361 : Int) * 3 ≤ (4 : Int) * 48829862857847148550889332110672200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40644943398589987105541574425450624442917 rfl
  have hBridge42 : (q11EdgeS000G005082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (48829862857847148550889332110672200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48829862857847148550889332110672199999999 rfl
  have hInt45 : (2 : Int) * 48829862857847148550889332110672200000000 ≤ (51558169344266202366005251339079391852361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57014782317104309996237089795893775557083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G005082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 132 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G005082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G005082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 51558169344266202366005251339079391852361 : Int) - (Nat.log2 6103732857230893568861166513834025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G005082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G005082F00LogDown_exact : rdn (q11EdgeS000G005082F00LogArgument / pow2z q11EdgeS000G005082F00LogK) = q11EdgeS000G005082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G005082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G005082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F00LogArgument = N3.frac (51558169344266202366005251339079391852361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48829862857847148550889332110672200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51558169344266202366005251339079391852361 : Int) * 1 * (48829862857847148550889332110672200000000 : Int) = (51558169344266202366005251339079391852361 : Int) * 6103732857230893568861166513834025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F00LogArgument / pow2z q11EdgeS000G005082F00LogK) = N3.frac (51558169344266202366005251339079391852361) (48829862857847148550889332110672200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48829862857847148550889332110672200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160945441642 : Int) * 48829862857847148550889332110672200000000 ≤ (51558169344266202366005251339079391852361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43144555965660447304436606393842578779136 rfl
  have hInt18 : (51558169344266202366005251339079391852361 : Int) * 1099511627776 < ((1160945441642 : Int)+1) * 48829862857847148550889332110672200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5685306892186701246452725716829621220863 rfl
  have hBridge19 : (rdn (q11EdgeS000G005082F00LogArgument / pow2z q11EdgeS000G005082F00LogK)) = N3.frac (1160945441642) 1099511627776 := root129_rdn_cert (1160945441642 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082F00LogDown = N3.frac (580472720821) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160945441642 : Int) * 549755813888 = (580472720821 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G005082F00LogArgument / pow2z q11EdgeS000G005082F00LogK)) = q11EdgeS000G005082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082F00LogUp_exact : rup (q11EdgeS000G005082F00LogArgument / pow2z q11EdgeS000G005082F00LogK) = q11EdgeS000G005082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G005082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G005082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F00LogArgument = N3.frac (51558169344266202366005251339079391852361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48829862857847148550889332110672200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51558169344266202366005251339079391852361 : Int) * 1 * (48829862857847148550889332110672200000000 : Int) = (51558169344266202366005251339079391852361 : Int) * 6103732857230893568861166513834025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F00LogArgument / pow2z q11EdgeS000G005082F00LogK) = N3.frac (51558169344266202366005251339079391852361) (48829862857847148550889332110672200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48829862857847148550889332110672200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160945441643 : Int)-1) * 48829862857847148550889332110672200000000 < (51558169344266202366005251339079391852361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43144555965660447304436606393842578779135 rfl
  have hInt18 : (51558169344266202366005251339079391852361 : Int) * 1099511627776 ≤ (1160945441643 : Int) * 48829862857847148550889332110672200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5685306892186701246452725716829621220864 rfl
  have hBridge19 : (rup (q11EdgeS000G005082F00LogArgument / pow2z q11EdgeS000G005082F00LogK)) = N3.frac (1160945441643) 1099511627776 := root129_rup_cert (1160945441643 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082F00LogUp = N3.frac (1160945441643) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160945441643 : Int) * 1099511627776 = (1160945441643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G005082F00LogArgument / pow2z q11EdgeS000G005082F00LogK)) = q11EdgeS000G005082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082F00LogY_exact : logCoordinate q11EdgeS000G005082F00LogDown = q11EdgeS000G005082F00LogY := by
  have hBridge1 : q11EdgeS000G005082F00LogDown = N3.frac (580472720821) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((580472720821 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (30716906933 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G005082F00LogDown - (1 : Rat)) = N3.frac (30716906933) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((580472720821 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1130228534709 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G005082F00LogDown + (1 : Rat)) = N3.frac (1130228534709) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30716906933 : Int) * 549755813888 * (1130228534709 : Int) = (30716906933 : Int) * 549755813888 * (1130228534709 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G005082F00LogDown - (1 : Rat)) / (q11EdgeS000G005082F00LogDown + (1 : Rat))) = N3.frac (30716906933) (1130228534709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G005082F00LogDown = ((q11EdgeS000G005082F00LogDown - (1 : Rat)) / (q11EdgeS000G005082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G005082F00LogDown = N3.frac (30716906933) (1130228534709) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G005082F00LogY = N3.frac (30716906933) (1130228534709) := rfl
  have hInt23 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30716906933 : Int) * 1130228534709 = (30716906933 : Int) * 1130228534709 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G005082F00LogDown = q11EdgeS000G005082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G005082F00LogH0 : Rat := ((1309876549038647276217848477083427363446390101274137544442030774595822351925650424290933238615065651855883905833239219162412 : Rat) / 1309553984139510882669936135979743031221196677813179310905466189248455801649430552350178611272932444172449767666455084199385)
def q11EdgeS000G005082F00LogH1 : Rat := ((341870905920011278132056007862269599765073538253783148411430795930905792468771020831187263390736043 : Rat) / 1025158155109053385914844387498614774996845521642388911027222855617810705819337664487083031086031585)
def q11EdgeS000G005082F00LogH2 : Rat := ((160589642274724227337721170574086780055897100695249868802945644832197460832 : Rat) / 802524566161479487526286503334497528228166250511884330532519976137390047785)
def q11EdgeS000G005082F00LogH3 : Rat := ((17960041263175397977590755916848438718338005884295 : Rat) / 125648062415142009793775073394541606931460865745597)
def q11EdgeS000G005082F00LogH4 : Rat := ((1562230411413195627339988 : Rat) / 14051581947374985394861491)
def q11EdgeS000G005082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082F00LogP1 : Rat := ((943528371530583466489 : Rat) / 1277416540670453217714681)
def q11EdgeS000G005082F00LogP2 : Rat := ((890245787883154748913317333749483785987121 : Rat) / 1631793018378467659659416537591449440668322931761)
def q11EdgeS000G005082F00LogP3 : Rat := ((839972158503354234745371564086364075400632963193237462889088169 : Rat) / 2084479392627219448120224683985707865527704546784115144240311626330883241)
def q11EdgeS000G005082F00LogP4 : Rat := ((792537562843698958758209479657246292096951261432803510651742193594174592640377868641 : Rat) / 2662748454828710093285310097398999415576222134136075093577202222383923911219058868797618262561121)
def q11EdgeS000G005082F00LogP5 : Rat := ((747781676046732733587883051246849864831389262994930467527817639853088397207906404663115870705379267471449 : Rat) / 3401438919842885409532301651895436444730380981332933275079132959086898186102417019091373016293331023824544851081701517401)
def q11EdgeS000G005082F00LogP6 : Rat := ((705553227060784049848382152031015683503614935904076929942375272410080108126871076795372450295313934093241221334051928255772561 : Rat) / 4345054338287541692129847220456080160315048894922929252629089723239899748180595727921829326790013494870706409970206258077597463431203451174664081)
theorem q11EdgeS000G005082F00LogH6_exact : hsum (q11EdgeS000G005082F00LogY ^ 2) 6 0 = q11EdgeS000G005082F00LogH6 := by
  have hBridge1 : q11EdgeS000G005082F00LogY = N3.frac (30716906933) (1130228534709) := rfl
  have hInt2 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30716906933 : Int) * (30716906933 : Int) * (1277416540670453217714681 : Int) = (943528371530583466489 : Int) * 1130228534709 * 1130228534709 := rfl
  have hBridge6 : (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) = N3.frac (943528371530583466489) (1277416540670453217714681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F00LogY ^ 2) = (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) := pow_two q11EdgeS000G005082F00LogY
  have hBridge8 : (q11EdgeS000G005082F00LogY ^ 2) = N3.frac (943528371530583466489) (1277416540670453217714681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G005082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G005082F00LogH5_exact : hsum (q11EdgeS000G005082F00LogY ^ 2) 5 1 = q11EdgeS000G005082F00LogH5 := by
  have hBridge1 : q11EdgeS000G005082F00LogY = N3.frac (30716906933) (1130228534709) := rfl
  have hInt2 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30716906933 : Int) * (30716906933 : Int) * (1277416540670453217714681 : Int) = (943528371530583466489 : Int) * 1130228534709 * 1130228534709 := rfl
  have hBridge6 : (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) = N3.frac (943528371530583466489) (1277416540670453217714681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F00LogY ^ 2) = (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) := pow_two q11EdgeS000G005082F00LogY
  have hBridge8 : (q11EdgeS000G005082F00LogY ^ 2) = N3.frac (943528371530583466489) (1277416540670453217714681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (943528371530583466489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1277416540670453217714681 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G005082F00LogY ^ 2) * q11EdgeS000G005082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082F00LogY ^ 2) * q11EdgeS000G005082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082F00LogY ^ 2) * q11EdgeS000G005082F00LogH6)) = q11EdgeS000G005082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F00LogY ^ 2) 5 0 q11EdgeS000G005082F00LogH6 q11EdgeS000G005082F00LogH5 q11EdgeS000G005082F00LogH6_exact hBridge32
theorem q11EdgeS000G005082F00LogH4_exact : hsum (q11EdgeS000G005082F00LogY ^ 2) 4 2 = q11EdgeS000G005082F00LogH4 := by
  have hBridge1 : q11EdgeS000G005082F00LogY = N3.frac (30716906933) (1130228534709) := rfl
  have hInt2 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30716906933 : Int) * (30716906933 : Int) * (1277416540670453217714681 : Int) = (943528371530583466489 : Int) * 1130228534709 * 1130228534709 := rfl
  have hBridge6 : (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) = N3.frac (943528371530583466489) (1277416540670453217714681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F00LogY ^ 2) = (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) := pow_two q11EdgeS000G005082F00LogY
  have hBridge8 : (q11EdgeS000G005082F00LogY ^ 2) = N3.frac (943528371530583466489) (1277416540670453217714681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F00LogH4 = N3.frac (1562230411413195627339988) (14051581947374985394861491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14051581947374985394861491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (943528371530583466489 : Int) * (1 : Int) * (14051581947374985394861491 : Int) = (943528371530583466489 : Int) * 1277416540670453217714681 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G005082F00LogY ^ 2) * q11EdgeS000G005082F00LogH5) = N3.frac (943528371530583466489) (14051581947374985394861491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14051581947374985394861491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14051581947374985394861491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14051581947374985394861491 + (943528371530583466489 : Int) * 9) * (14051581947374985394861491 : Int) = (1562230411413195627339988 : Int) * 9 * 14051581947374985394861491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082F00LogY ^ 2) * q11EdgeS000G005082F00LogH5)) = N3.frac (1562230411413195627339988) (14051581947374985394861491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14051581947374985394861491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14051581947374985394861491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1562230411413195627339988 : Int) * 14051581947374985394861491 = (1562230411413195627339988 : Int) * 14051581947374985394861491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082F00LogY ^ 2) * q11EdgeS000G005082F00LogH5)) = q11EdgeS000G005082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F00LogY ^ 2) 4 1 q11EdgeS000G005082F00LogH5 q11EdgeS000G005082F00LogH4 q11EdgeS000G005082F00LogH5_exact hBridge32
theorem q11EdgeS000G005082F00LogH3_exact : hsum (q11EdgeS000G005082F00LogY ^ 2) 3 3 = q11EdgeS000G005082F00LogH3 := by
  have hBridge1 : q11EdgeS000G005082F00LogY = N3.frac (30716906933) (1130228534709) := rfl
  have hInt2 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30716906933 : Int) * (30716906933 : Int) * (1277416540670453217714681 : Int) = (943528371530583466489 : Int) * 1130228534709 * 1130228534709 := rfl
  have hBridge6 : (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) = N3.frac (943528371530583466489) (1277416540670453217714681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F00LogY ^ 2) = (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) := pow_two q11EdgeS000G005082F00LogY
  have hBridge8 : (q11EdgeS000G005082F00LogY ^ 2) = N3.frac (943528371530583466489) (1277416540670453217714681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F00LogH3 = N3.frac (17960041263175397977590755916848438718338005884295) (125648062415142009793775073394541606931460865745597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F00LogH4 = N3.frac (1562230411413195627339988) (14051581947374985394861491) := rfl
  have hInt19 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14051581947374985394861491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17949723202163144256253581913505943847351552249371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (943528371530583466489 : Int) * (1562230411413195627339988 : Int) * (17949723202163144256253581913505943847351552249371 : Int) = (1474008716036245905310571906070695855207662132 : Int) * 1277416540670453217714681 * 14051581947374985394861491 := rfl
  have hBridge23 : ((q11EdgeS000G005082F00LogY ^ 2) * q11EdgeS000G005082F00LogH4) = N3.frac (1474008716036245905310571906070695855207662132) (17949723202163144256253581913505943847351552249371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17949723202163144256253581913505943847351552249371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125648062415142009793775073394541606931460865745597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17949723202163144256253581913505943847351552249371 + (1474008716036245905310571906070695855207662132 : Int) * 7) * (125648062415142009793775073394541606931460865745597 : Int) = (17960041263175397977590755916848438718338005884295 : Int) * 7 * 17949723202163144256253581913505943847351552249371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082F00LogY ^ 2) * q11EdgeS000G005082F00LogH4)) = N3.frac (17960041263175397977590755916848438718338005884295) (125648062415142009793775073394541606931460865745597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125648062415142009793775073394541606931460865745597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125648062415142009793775073394541606931460865745597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17960041263175397977590755916848438718338005884295 : Int) * 125648062415142009793775073394541606931460865745597 = (17960041263175397977590755916848438718338005884295 : Int) * 125648062415142009793775073394541606931460865745597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082F00LogY ^ 2) * q11EdgeS000G005082F00LogH4)) = q11EdgeS000G005082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F00LogY ^ 2) 3 2 q11EdgeS000G005082F00LogH4 q11EdgeS000G005082F00LogH3 q11EdgeS000G005082F00LogH4_exact hBridge32
theorem q11EdgeS000G005082F00LogH2_exact : hsum (q11EdgeS000G005082F00LogY ^ 2) 2 4 = q11EdgeS000G005082F00LogH2 := by
  have hBridge1 : q11EdgeS000G005082F00LogY = N3.frac (30716906933) (1130228534709) := rfl
  have hInt2 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30716906933 : Int) * (30716906933 : Int) * (1277416540670453217714681 : Int) = (943528371530583466489 : Int) * 1130228534709 * 1130228534709 := rfl
  have hBridge6 : (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) = N3.frac (943528371530583466489) (1277416540670453217714681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F00LogY ^ 2) = (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) := pow_two q11EdgeS000G005082F00LogY
  have hBridge8 : (q11EdgeS000G005082F00LogY ^ 2) = N3.frac (943528371530583466489) (1277416540670453217714681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F00LogH2 = N3.frac (160589642274724227337721170574086780055897100695249868802945644832197460832) (802524566161479487526286503334497528228166250511884330532519976137390047785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F00LogH3 = N3.frac (17960041263175397977590755916848438718338005884295) (125648062415142009793775073394541606931460865745597) := rfl
  have hInt19 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125648062415142009793775073394541606931460865745597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (160504913232295897505257300666899505645633250102376866106503995227478009557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (943528371530583466489 : Int) * (17960041263175397977590755916848438718338005884295 : Int) * (160504913232295897505257300666899505645633250102376866106503995227478009557 : Int) = (16945808485665966492773981437454882052770118574600539288329920943890255 : Int) * 1277416540670453217714681 * 125648062415142009793775073394541606931460865745597 := rfl
  have hBridge23 : ((q11EdgeS000G005082F00LogY ^ 2) * q11EdgeS000G005082F00LogH3) = N3.frac (16945808485665966492773981437454882052770118574600539288329920943890255) (160504913232295897505257300666899505645633250102376866106503995227478009557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160504913232295897505257300666899505645633250102376866106503995227478009557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (802524566161479487526286503334497528228166250511884330532519976137390047785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 160504913232295897505257300666899505645633250102376866106503995227478009557 + (16945808485665966492773981437454882052770118574600539288329920943890255 : Int) * 5) * (802524566161479487526286503334497528228166250511884330532519976137390047785 : Int) = (160589642274724227337721170574086780055897100695249868802945644832197460832 : Int) * 5 * 160504913232295897505257300666899505645633250102376866106503995227478009557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082F00LogY ^ 2) * q11EdgeS000G005082F00LogH3)) = N3.frac (160589642274724227337721170574086780055897100695249868802945644832197460832) (802524566161479487526286503334497528228166250511884330532519976137390047785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (802524566161479487526286503334497528228166250511884330532519976137390047785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (802524566161479487526286503334497528228166250511884330532519976137390047785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160589642274724227337721170574086780055897100695249868802945644832197460832 : Int) * 802524566161479487526286503334497528228166250511884330532519976137390047785 = (160589642274724227337721170574086780055897100695249868802945644832197460832 : Int) * 802524566161479487526286503334497528228166250511884330532519976137390047785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082F00LogY ^ 2) * q11EdgeS000G005082F00LogH3)) = q11EdgeS000G005082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F00LogY ^ 2) 2 3 q11EdgeS000G005082F00LogH3 q11EdgeS000G005082F00LogH2 q11EdgeS000G005082F00LogH3_exact hBridge32
theorem q11EdgeS000G005082F00LogH1_exact : hsum (q11EdgeS000G005082F00LogY ^ 2) 1 5 = q11EdgeS000G005082F00LogH1 := by
  have hBridge1 : q11EdgeS000G005082F00LogY = N3.frac (30716906933) (1130228534709) := rfl
  have hInt2 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30716906933 : Int) * (30716906933 : Int) * (1277416540670453217714681 : Int) = (943528371530583466489 : Int) * 1130228534709 * 1130228534709 := rfl
  have hBridge6 : (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) = N3.frac (943528371530583466489) (1277416540670453217714681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F00LogY ^ 2) = (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) := pow_two q11EdgeS000G005082F00LogY
  have hBridge8 : (q11EdgeS000G005082F00LogY ^ 2) = N3.frac (943528371530583466489) (1277416540670453217714681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F00LogH1 = N3.frac (341870905920011278132056007862269599765073538253783148411430795930905792468771020831187263390736043) (1025158155109053385914844387498614774996845521642388911027222855617810705819337664487083031086031585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F00LogH2 = N3.frac (160589642274724227337721170574086780055897100695249868802945644832197460832) (802524566161479487526286503334497528228166250511884330532519976137390047785) := rfl
  have hInt19 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (802524566161479487526286503334497528228166250511884330532519976137390047785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1025158155109053385914844387498614774996845521642388911027222855617810705819337664487083031086031585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (943528371530583466489 : Int) * (160589642274724227337721170574086780055897100695249868802945644832197460832 : Int) * (1025158155109053385914844387498614774996845521642388911027222855617810705819337664487083031086031585 : Int) = (151520883660149493774545362731341432791697706320178069023177391635557195658466002159586362058848 : Int) * 1277416540670453217714681 * 802524566161479487526286503334497528228166250511884330532519976137390047785 := rfl
  have hBridge23 : ((q11EdgeS000G005082F00LogY ^ 2) * q11EdgeS000G005082F00LogH2) = N3.frac (151520883660149493774545362731341432791697706320178069023177391635557195658466002159586362058848) (1025158155109053385914844387498614774996845521642388911027222855617810705819337664487083031086031585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1025158155109053385914844387498614774996845521642388911027222855617810705819337664487083031086031585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1025158155109053385914844387498614774996845521642388911027222855617810705819337664487083031086031585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1025158155109053385914844387498614774996845521642388911027222855617810705819337664487083031086031585 + (151520883660149493774545362731341432791697706320178069023177391635557195658466002159586362058848 : Int) * 3) * (1025158155109053385914844387498614774996845521642388911027222855617810705819337664487083031086031585 : Int) = (341870905920011278132056007862269599765073538253783148411430795930905792468771020831187263390736043 : Int) * 3 * 1025158155109053385914844387498614774996845521642388911027222855617810705819337664487083031086031585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082F00LogY ^ 2) * q11EdgeS000G005082F00LogH2)) = N3.frac (341870905920011278132056007862269599765073538253783148411430795930905792468771020831187263390736043) (1025158155109053385914844387498614774996845521642388911027222855617810705819337664487083031086031585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1025158155109053385914844387498614774996845521642388911027222855617810705819337664487083031086031585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1025158155109053385914844387498614774996845521642388911027222855617810705819337664487083031086031585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (341870905920011278132056007862269599765073538253783148411430795930905792468771020831187263390736043 : Int) * 1025158155109053385914844387498614774996845521642388911027222855617810705819337664487083031086031585 = (341870905920011278132056007862269599765073538253783148411430795930905792468771020831187263390736043 : Int) * 1025158155109053385914844387498614774996845521642388911027222855617810705819337664487083031086031585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082F00LogY ^ 2) * q11EdgeS000G005082F00LogH2)) = q11EdgeS000G005082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F00LogY ^ 2) 1 4 q11EdgeS000G005082F00LogH2 q11EdgeS000G005082F00LogH1 q11EdgeS000G005082F00LogH2_exact hBridge32
theorem q11EdgeS000G005082F00LogH0_exact : hsum (q11EdgeS000G005082F00LogY ^ 2) 0 6 = q11EdgeS000G005082F00LogH0 := by
  have hBridge1 : q11EdgeS000G005082F00LogY = N3.frac (30716906933) (1130228534709) := rfl
  have hInt2 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30716906933 : Int) * (30716906933 : Int) * (1277416540670453217714681 : Int) = (943528371530583466489 : Int) * 1130228534709 * 1130228534709 := rfl
  have hBridge6 : (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) = N3.frac (943528371530583466489) (1277416540670453217714681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F00LogY ^ 2) = (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) := pow_two q11EdgeS000G005082F00LogY
  have hBridge8 : (q11EdgeS000G005082F00LogY ^ 2) = N3.frac (943528371530583466489) (1277416540670453217714681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F00LogH0 = N3.frac (1309876549038647276217848477083427363446390101274137544442030774595822351925650424290933238615065651855883905833239219162412) (1309553984139510882669936135979743031221196677813179310905466189248455801649430552350178611272932444172449767666455084199385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F00LogH1 = N3.frac (341870905920011278132056007862269599765073538253783148411430795930905792468771020831187263390736043) (1025158155109053385914844387498614774996845521642388911027222855617810705819337664487083031086031585) := rfl
  have hInt19 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1025158155109053385914844387498614774996845521642388911027222855617810705819337664487083031086031585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1309553984139510882669936135979743031221196677813179310905466189248455801649430552350178611272932444172449767666455084199385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (943528371530583466489 : Int) * (341870905920011278132056007862269599765073538253783148411430795930905792468771020831187263390736043 : Int) * (1309553984139510882669936135979743031221196677813179310905466189248455801649430552350178611272932444172449767666455084199385 : Int) = (322564899136393547912341103684332225193423460958233536564585347366550276219871940754627342133207683434138166784134963027 : Int) * 1277416540670453217714681 * 1025158155109053385914844387498614774996845521642388911027222855617810705819337664487083031086031585 := rfl
  have hBridge23 : ((q11EdgeS000G005082F00LogY ^ 2) * q11EdgeS000G005082F00LogH1) = N3.frac (322564899136393547912341103684332225193423460958233536564585347366550276219871940754627342133207683434138166784134963027) (1309553984139510882669936135979743031221196677813179310905466189248455801649430552350178611272932444172449767666455084199385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1309553984139510882669936135979743031221196677813179310905466189248455801649430552350178611272932444172449767666455084199385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1309553984139510882669936135979743031221196677813179310905466189248455801649430552350178611272932444172449767666455084199385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1309553984139510882669936135979743031221196677813179310905466189248455801649430552350178611272932444172449767666455084199385 + (322564899136393547912341103684332225193423460958233536564585347366550276219871940754627342133207683434138166784134963027 : Int) * 1) * (1309553984139510882669936135979743031221196677813179310905466189248455801649430552350178611272932444172449767666455084199385 : Int) = (1309876549038647276217848477083427363446390101274137544442030774595822351925650424290933238615065651855883905833239219162412 : Int) * 1 * 1309553984139510882669936135979743031221196677813179310905466189248455801649430552350178611272932444172449767666455084199385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082F00LogY ^ 2) * q11EdgeS000G005082F00LogH1)) = N3.frac (1309876549038647276217848477083427363446390101274137544442030774595822351925650424290933238615065651855883905833239219162412) (1309553984139510882669936135979743031221196677813179310905466189248455801649430552350178611272932444172449767666455084199385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1309553984139510882669936135979743031221196677813179310905466189248455801649430552350178611272932444172449767666455084199385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1309553984139510882669936135979743031221196677813179310905466189248455801649430552350178611272932444172449767666455084199385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1309876549038647276217848477083427363446390101274137544442030774595822351925650424290933238615065651855883905833239219162412 : Int) * 1309553984139510882669936135979743031221196677813179310905466189248455801649430552350178611272932444172449767666455084199385 = (1309876549038647276217848477083427363446390101274137544442030774595822351925650424290933238615065651855883905833239219162412 : Int) * 1309553984139510882669936135979743031221196677813179310905466189248455801649430552350178611272932444172449767666455084199385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082F00LogY ^ 2) * q11EdgeS000G005082F00LogH1)) = q11EdgeS000G005082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F00LogY ^ 2) 0 5 q11EdgeS000G005082F00LogH1 q11EdgeS000G005082F00LogH0 q11EdgeS000G005082F00LogH1_exact hBridge32
theorem q11EdgeS000G005082F00LogP0_exact : (q11EdgeS000G005082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G005082F00LogP0 := by
  have hBridge1 : q11EdgeS000G005082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G005082F00LogP1_exact : (q11EdgeS000G005082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G005082F00LogP1 := by
  have hBridge1 : q11EdgeS000G005082F00LogP1 = N3.frac (943528371530583466489) (1277416540670453217714681) := rfl
  have hBridge2 : q11EdgeS000G005082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082F00LogY = N3.frac (30716906933) (1130228534709) := rfl
  have hInt4 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30716906933 : Int) * (30716906933 : Int) * (1277416540670453217714681 : Int) = (943528371530583466489 : Int) * 1130228534709 * 1130228534709 := rfl
  have hBridge8 : (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) = N3.frac (943528371530583466489) (1277416540670453217714681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F00LogY ^ 2) = (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) := pow_two q11EdgeS000G005082F00LogY
  have hBridge10 : (q11EdgeS000G005082F00LogY ^ 2) = N3.frac (943528371530583466489) (1277416540670453217714681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (943528371530583466489 : Int) * (1277416540670453217714681 : Int) = (943528371530583466489 : Int) * 1 * 1277416540670453217714681 := rfl
  have hBridge15 : (q11EdgeS000G005082F00LogP0 * (q11EdgeS000G005082F00LogY ^ 2)) = N3.frac (943528371530583466489) (1277416540670453217714681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (943528371530583466489 : Int) * 1277416540670453217714681 = (943528371530583466489 : Int) * 1277416540670453217714681 := rfl
  have hBridge19 : (q11EdgeS000G005082F00LogP0 * (q11EdgeS000G005082F00LogY ^ 2)) = q11EdgeS000G005082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F00LogY ^ 2) 0 q11EdgeS000G005082F00LogP0 q11EdgeS000G005082F00LogP1 q11EdgeS000G005082F00LogP0_exact hBridge19
theorem q11EdgeS000G005082F00LogP2_exact : (q11EdgeS000G005082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G005082F00LogP2 := by
  have hBridge1 : q11EdgeS000G005082F00LogP2 = N3.frac (890245787883154748913317333749483785987121) (1631793018378467659659416537591449440668322931761) := rfl
  have hBridge2 : q11EdgeS000G005082F00LogP1 = N3.frac (943528371530583466489) (1277416540670453217714681) := rfl
  have hBridge3 : q11EdgeS000G005082F00LogY = N3.frac (30716906933) (1130228534709) := rfl
  have hInt4 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30716906933 : Int) * (30716906933 : Int) * (1277416540670453217714681 : Int) = (943528371530583466489 : Int) * 1130228534709 * 1130228534709 := rfl
  have hBridge8 : (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) = N3.frac (943528371530583466489) (1277416540670453217714681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F00LogY ^ 2) = (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) := pow_two q11EdgeS000G005082F00LogY
  have hBridge10 : (q11EdgeS000G005082F00LogY ^ 2) = N3.frac (943528371530583466489) (1277416540670453217714681) := hBridge9.trans hBridge8
  have hInt11 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1631793018378467659659416537591449440668322931761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (943528371530583466489 : Int) * (943528371530583466489 : Int) * (1631793018378467659659416537591449440668322931761 : Int) = (890245787883154748913317333749483785987121 : Int) * 1277416540670453217714681 * 1277416540670453217714681 := rfl
  have hBridge15 : (q11EdgeS000G005082F00LogP1 * (q11EdgeS000G005082F00LogY ^ 2)) = N3.frac (890245787883154748913317333749483785987121) (1631793018378467659659416537591449440668322931761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1631793018378467659659416537591449440668322931761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1631793018378467659659416537591449440668322931761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (890245787883154748913317333749483785987121 : Int) * 1631793018378467659659416537591449440668322931761 = (890245787883154748913317333749483785987121 : Int) * 1631793018378467659659416537591449440668322931761 := rfl
  have hBridge19 : (q11EdgeS000G005082F00LogP1 * (q11EdgeS000G005082F00LogY ^ 2)) = q11EdgeS000G005082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F00LogY ^ 2) 1 q11EdgeS000G005082F00LogP1 q11EdgeS000G005082F00LogP2 q11EdgeS000G005082F00LogP1_exact hBridge19
theorem q11EdgeS000G005082F00LogP3_exact : (q11EdgeS000G005082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G005082F00LogP3 := by
  have hBridge1 : q11EdgeS000G005082F00LogP3 = N3.frac (839972158503354234745371564086364075400632963193237462889088169) (2084479392627219448120224683985707865527704546784115144240311626330883241) := rfl
  have hBridge2 : q11EdgeS000G005082F00LogP2 = N3.frac (890245787883154748913317333749483785987121) (1631793018378467659659416537591449440668322931761) := rfl
  have hBridge3 : q11EdgeS000G005082F00LogY = N3.frac (30716906933) (1130228534709) := rfl
  have hInt4 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30716906933 : Int) * (30716906933 : Int) * (1277416540670453217714681 : Int) = (943528371530583466489 : Int) * 1130228534709 * 1130228534709 := rfl
  have hBridge8 : (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) = N3.frac (943528371530583466489) (1277416540670453217714681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F00LogY ^ 2) = (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) := pow_two q11EdgeS000G005082F00LogY
  have hBridge10 : (q11EdgeS000G005082F00LogY ^ 2) = N3.frac (943528371530583466489) (1277416540670453217714681) := hBridge9.trans hBridge8
  have hInt11 : (1631793018378467659659416537591449440668322931761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2084479392627219448120224683985707865527704546784115144240311626330883241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (890245787883154748913317333749483785987121 : Int) * (943528371530583466489 : Int) * (2084479392627219448120224683985707865527704546784115144240311626330883241 : Int) = (839972158503354234745371564086364075400632963193237462889088169 : Int) * 1631793018378467659659416537591449440668322931761 * 1277416540670453217714681 := rfl
  have hBridge15 : (q11EdgeS000G005082F00LogP2 * (q11EdgeS000G005082F00LogY ^ 2)) = N3.frac (839972158503354234745371564086364075400632963193237462889088169) (2084479392627219448120224683985707865527704546784115144240311626330883241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2084479392627219448120224683985707865527704546784115144240311626330883241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2084479392627219448120224683985707865527704546784115144240311626330883241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (839972158503354234745371564086364075400632963193237462889088169 : Int) * 2084479392627219448120224683985707865527704546784115144240311626330883241 = (839972158503354234745371564086364075400632963193237462889088169 : Int) * 2084479392627219448120224683985707865527704546784115144240311626330883241 := rfl
  have hBridge19 : (q11EdgeS000G005082F00LogP2 * (q11EdgeS000G005082F00LogY ^ 2)) = q11EdgeS000G005082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F00LogY ^ 2) 2 q11EdgeS000G005082F00LogP2 q11EdgeS000G005082F00LogP3 q11EdgeS000G005082F00LogP2_exact hBridge19
theorem q11EdgeS000G005082F00LogP4_exact : (q11EdgeS000G005082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G005082F00LogP4 := by
  have hBridge1 : q11EdgeS000G005082F00LogP4 = N3.frac (792537562843698958758209479657246292096951261432803510651742193594174592640377868641) (2662748454828710093285310097398999415576222134136075093577202222383923911219058868797618262561121) := rfl
  have hBridge2 : q11EdgeS000G005082F00LogP3 = N3.frac (839972158503354234745371564086364075400632963193237462889088169) (2084479392627219448120224683985707865527704546784115144240311626330883241) := rfl
  have hBridge3 : q11EdgeS000G005082F00LogY = N3.frac (30716906933) (1130228534709) := rfl
  have hInt4 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30716906933 : Int) * (30716906933 : Int) * (1277416540670453217714681 : Int) = (943528371530583466489 : Int) * 1130228534709 * 1130228534709 := rfl
  have hBridge8 : (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) = N3.frac (943528371530583466489) (1277416540670453217714681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F00LogY ^ 2) = (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) := pow_two q11EdgeS000G005082F00LogY
  have hBridge10 : (q11EdgeS000G005082F00LogY ^ 2) = N3.frac (943528371530583466489) (1277416540670453217714681) := hBridge9.trans hBridge8
  have hInt11 : (2084479392627219448120224683985707865527704546784115144240311626330883241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2662748454828710093285310097398999415576222134136075093577202222383923911219058868797618262561121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (839972158503354234745371564086364075400632963193237462889088169 : Int) * (943528371530583466489 : Int) * (2662748454828710093285310097398999415576222134136075093577202222383923911219058868797618262561121 : Int) = (792537562843698958758209479657246292096951261432803510651742193594174592640377868641 : Int) * 2084479392627219448120224683985707865527704546784115144240311626330883241 * 1277416540670453217714681 := rfl
  have hBridge15 : (q11EdgeS000G005082F00LogP3 * (q11EdgeS000G005082F00LogY ^ 2)) = N3.frac (792537562843698958758209479657246292096951261432803510651742193594174592640377868641) (2662748454828710093285310097398999415576222134136075093577202222383923911219058868797618262561121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2662748454828710093285310097398999415576222134136075093577202222383923911219058868797618262561121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2662748454828710093285310097398999415576222134136075093577202222383923911219058868797618262561121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (792537562843698958758209479657246292096951261432803510651742193594174592640377868641 : Int) * 2662748454828710093285310097398999415576222134136075093577202222383923911219058868797618262561121 = (792537562843698958758209479657246292096951261432803510651742193594174592640377868641 : Int) * 2662748454828710093285310097398999415576222134136075093577202222383923911219058868797618262561121 := rfl
  have hBridge19 : (q11EdgeS000G005082F00LogP3 * (q11EdgeS000G005082F00LogY ^ 2)) = q11EdgeS000G005082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F00LogY ^ 2) 3 q11EdgeS000G005082F00LogP3 q11EdgeS000G005082F00LogP4 q11EdgeS000G005082F00LogP3_exact hBridge19
theorem q11EdgeS000G005082F00LogP5_exact : (q11EdgeS000G005082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G005082F00LogP5 := by
  have hBridge1 : q11EdgeS000G005082F00LogP5 = N3.frac (747781676046732733587883051246849864831389262994930467527817639853088397207906404663115870705379267471449) (3401438919842885409532301651895436444730380981332933275079132959086898186102417019091373016293331023824544851081701517401) := rfl
  have hBridge2 : q11EdgeS000G005082F00LogP4 = N3.frac (792537562843698958758209479657246292096951261432803510651742193594174592640377868641) (2662748454828710093285310097398999415576222134136075093577202222383923911219058868797618262561121) := rfl
  have hBridge3 : q11EdgeS000G005082F00LogY = N3.frac (30716906933) (1130228534709) := rfl
  have hInt4 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30716906933 : Int) * (30716906933 : Int) * (1277416540670453217714681 : Int) = (943528371530583466489 : Int) * 1130228534709 * 1130228534709 := rfl
  have hBridge8 : (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) = N3.frac (943528371530583466489) (1277416540670453217714681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F00LogY ^ 2) = (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) := pow_two q11EdgeS000G005082F00LogY
  have hBridge10 : (q11EdgeS000G005082F00LogY ^ 2) = N3.frac (943528371530583466489) (1277416540670453217714681) := hBridge9.trans hBridge8
  have hInt11 : (2662748454828710093285310097398999415576222134136075093577202222383923911219058868797618262561121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3401438919842885409532301651895436444730380981332933275079132959086898186102417019091373016293331023824544851081701517401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (792537562843698958758209479657246292096951261432803510651742193594174592640377868641 : Int) * (943528371530583466489 : Int) * (3401438919842885409532301651895436444730380981332933275079132959086898186102417019091373016293331023824544851081701517401 : Int) = (747781676046732733587883051246849864831389262994930467527817639853088397207906404663115870705379267471449 : Int) * 2662748454828710093285310097398999415576222134136075093577202222383923911219058868797618262561121 * 1277416540670453217714681 := rfl
  have hBridge15 : (q11EdgeS000G005082F00LogP4 * (q11EdgeS000G005082F00LogY ^ 2)) = N3.frac (747781676046732733587883051246849864831389262994930467527817639853088397207906404663115870705379267471449) (3401438919842885409532301651895436444730380981332933275079132959086898186102417019091373016293331023824544851081701517401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3401438919842885409532301651895436444730380981332933275079132959086898186102417019091373016293331023824544851081701517401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3401438919842885409532301651895436444730380981332933275079132959086898186102417019091373016293331023824544851081701517401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (747781676046732733587883051246849864831389262994930467527817639853088397207906404663115870705379267471449 : Int) * 3401438919842885409532301651895436444730380981332933275079132959086898186102417019091373016293331023824544851081701517401 = (747781676046732733587883051246849864831389262994930467527817639853088397207906404663115870705379267471449 : Int) * 3401438919842885409532301651895436444730380981332933275079132959086898186102417019091373016293331023824544851081701517401 := rfl
  have hBridge19 : (q11EdgeS000G005082F00LogP4 * (q11EdgeS000G005082F00LogY ^ 2)) = q11EdgeS000G005082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F00LogY ^ 2) 4 q11EdgeS000G005082F00LogP4 q11EdgeS000G005082F00LogP5 q11EdgeS000G005082F00LogP4_exact hBridge19
theorem q11EdgeS000G005082F00LogP6_exact : (q11EdgeS000G005082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G005082F00LogP6 := by
  have hBridge1 : q11EdgeS000G005082F00LogP6 = N3.frac (705553227060784049848382152031015683503614935904076929942375272410080108126871076795372450295313934093241221334051928255772561) (4345054338287541692129847220456080160315048894922929252629089723239899748180595727921829326790013494870706409970206258077597463431203451174664081) := rfl
  have hBridge2 : q11EdgeS000G005082F00LogP5 = N3.frac (747781676046732733587883051246849864831389262994930467527817639853088397207906404663115870705379267471449) (3401438919842885409532301651895436444730380981332933275079132959086898186102417019091373016293331023824544851081701517401) := rfl
  have hBridge3 : q11EdgeS000G005082F00LogY = N3.frac (30716906933) (1130228534709) := rfl
  have hInt4 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30716906933 : Int) * (30716906933 : Int) * (1277416540670453217714681 : Int) = (943528371530583466489 : Int) * 1130228534709 * 1130228534709 := rfl
  have hBridge8 : (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) = N3.frac (943528371530583466489) (1277416540670453217714681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F00LogY ^ 2) = (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) := pow_two q11EdgeS000G005082F00LogY
  have hBridge10 : (q11EdgeS000G005082F00LogY ^ 2) = N3.frac (943528371530583466489) (1277416540670453217714681) := hBridge9.trans hBridge8
  have hInt11 : (3401438919842885409532301651895436444730380981332933275079132959086898186102417019091373016293331023824544851081701517401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4345054338287541692129847220456080160315048894922929252629089723239899748180595727921829326790013494870706409970206258077597463431203451174664081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (747781676046732733587883051246849864831389262994930467527817639853088397207906404663115870705379267471449 : Int) * (943528371530583466489 : Int) * (4345054338287541692129847220456080160315048894922929252629089723239899748180595727921829326790013494870706409970206258077597463431203451174664081 : Int) = (705553227060784049848382152031015683503614935904076929942375272410080108126871076795372450295313934093241221334051928255772561 : Int) * 3401438919842885409532301651895436444730380981332933275079132959086898186102417019091373016293331023824544851081701517401 * 1277416540670453217714681 := rfl
  have hBridge15 : (q11EdgeS000G005082F00LogP5 * (q11EdgeS000G005082F00LogY ^ 2)) = N3.frac (705553227060784049848382152031015683503614935904076929942375272410080108126871076795372450295313934093241221334051928255772561) (4345054338287541692129847220456080160315048894922929252629089723239899748180595727921829326790013494870706409970206258077597463431203451174664081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4345054338287541692129847220456080160315048894922929252629089723239899748180595727921829326790013494870706409970206258077597463431203451174664081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4345054338287541692129847220456080160315048894922929252629089723239899748180595727921829326790013494870706409970206258077597463431203451174664081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (705553227060784049848382152031015683503614935904076929942375272410080108126871076795372450295313934093241221334051928255772561 : Int) * 4345054338287541692129847220456080160315048894922929252629089723239899748180595727921829326790013494870706409970206258077597463431203451174664081 = (705553227060784049848382152031015683503614935904076929942375272410080108126871076795372450295313934093241221334051928255772561 : Int) * 4345054338287541692129847220456080160315048894922929252629089723239899748180595727921829326790013494870706409970206258077597463431203451174664081 := rfl
  have hBridge19 : (q11EdgeS000G005082F00LogP5 * (q11EdgeS000G005082F00LogY ^ 2)) = q11EdgeS000G005082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F00LogY ^ 2) 5 q11EdgeS000G005082F00LogP5 q11EdgeS000G005082F00LogP6 q11EdgeS000G005082F00LogP5_exact hBridge19
def q11EdgeS000G005082F00LogPositive : QI := ⟨((1173074532543 : Rat) / 549755813888), ((18329289571 : Rat) / 8589934592)⟩
theorem q11EdgeS000G005082F00LogPositive_exact : logPos q11EdgeS000G005082F00LogArgument q11EdgeS000G005082F00LogK = q11EdgeS000G005082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G005082F00LogArgument q11EdgeS000G005082F00LogK q11EdgeS000G005082F00LogDown q11EdgeS000G005082F00LogUp q11EdgeS000G005082F00LogY q11EdgeS000G005082F00LogH0 q11EdgeS000G005082F00LogP6 q11EdgeS000G005082F00LogPositive
    q11EdgeS000G005082F00LogDown_exact q11EdgeS000G005082F00LogUp_exact q11EdgeS000G005082F00LogY_exact q11EdgeS000G005082F00LogH0_exact q11EdgeS000G005082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F00LogDown = N3.frac (580472720821) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G005082F00LogUp = N3.frac (1160945441643) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G005082F00LogY = N3.frac (30716906933) (1130228534709) := rfl
  have hBridge7 : q11EdgeS000G005082F00LogH0 = N3.frac (1309876549038647276217848477083427363446390101274137544442030774595822351925650424290933238615065651855883905833239219162412) (1309553984139510882669936135979743031221196677813179310905466189248455801649430552350178611272932444172449767666455084199385) := rfl
  have hBridge8 : q11EdgeS000G005082F00LogP6 = N3.frac (705553227060784049848382152031015683503614935904076929942375272410080108126871076795372450295313934093241221334051928255772561) (4345054338287541692129847220456080160315048894922929252629089723239899748180595727921829326790013494870706409970206258077597463431203451174664081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (580472720821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 580472720820 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G005082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1130228534709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1130228534708 rfl
  have hInt15 : (0 : Int) * 1130228534709 ≤ (30716906933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30716906933 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G005082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1309553984139510882669936135979743031221196677813179310905466189248455801649430552350178611272932444172449767666455084199385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1480095280616332411152001140654994340283487160026288423013359395092824290639185838486998888073438945650573847016565016067034126948953965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30716906933 : Int) * (1309876549038647276217848477083427363446390101274137544442030774595822351925650424290933238615065651855883905833239219162412 : Int) * (1480095280616332411152001140654994340283487160026288423013359395092824290639185838486998888073438945650573847016565016067034126948953965 : Int) = (40235356050539339003797595904067421599648330875650127672467010716781775874701377418436558806255253439742164663932144912937399615802396 : Int) * 1130228534709 * 1309553984139510882669936135979743031221196677813179310905466189248455801649430552350178611272932444172449767666455084199385 := rfl
  have hBridge21 : (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogH0) = N3.frac (40235356050539339003797595904067421599648330875650127672467010716781775874701377418436558806255253439742164663932144912937399615802396) (1480095280616332411152001140654994340283487160026288423013359395092824290639185838486998888073438945650573847016565016067034126948953965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1480095280616332411152001140654994340283487160026288423013359395092824290639185838486998888073438945650573847016565016067034126948953965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1480095280616332411152001140654994340283487160026288423013359395092824290639185838486998888073438945650573847016565016067034126948953965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (40235356050539339003797595904067421599648330875650127672467010716781775874701377418436558806255253439742164663932144912937399615802396 : Int) * (1480095280616332411152001140654994340283487160026288423013359395092824290639185838486998888073438945650573847016565016067034126948953965 : Int) = (80470712101078678007595191808134843199296661751300255344934021433563551749402754836873117612510506879484329327864289825874799231604792 : Int) * 1 * 1480095280616332411152001140654994340283487160026288423013359395092824290639185838486998888073438945650573847016565016067034126948953965 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogH0)) = N3.frac (80470712101078678007595191808134843199296661751300255344934021433563551749402754836873117612510506879484329327864289825874799231604792) (1480095280616332411152001140654994340283487160026288423013359395092824290639185838486998888073438945650573847016565016067034126948953965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4345054338287541692129847220456080160315048894922929252629089723239899748180595727921829326790013494870706409970206258077597463431203451174664081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4910904397993711843005663621340111970282723524310432038685048563765922236470212798275794397712660870842054593148360047413544876312984288049604409093924087429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30716906933 : Int) * (705553227060784049848382152031015683503614935904076929942375272410080108126871076795372450295313934093241221334051928255772561 : Int) * (4910904397993711843005663621340111970282723524310432038685048563765922236470212798275794397712660870842054593148360047413544876312984288049604409093924087429 : Int) = (21672412811903920793203587324554965679643923355234291272312302295580953292407675822412951440793326479560186340037327184021758776252065413 : Int) * 1130228534709 * 4345054338287541692129847220456080160315048894922929252629089723239899748180595727921829326790013494870706409970206258077597463431203451174664081 := rfl
  have hBridge31 : (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogP6) = N3.frac (21672412811903920793203587324554965679643923355234291272312302295580953292407675822412951440793326479560186340037327184021758776252065413) (4910904397993711843005663621340111970282723524310432038685048563765922236470212798275794397712660870842054593148360047413544876312984288049604409093924087429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1130228534709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (30716906933 : Int) * (30716906933 : Int) * (1277416540670453217714681 : Int) = (943528371530583466489 : Int) * 1130228534709 * 1130228534709 := rfl
  have hBridge36 : (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) = N3.frac (943528371530583466489) (1277416540670453217714681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G005082F00LogY ^ 2) = (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogY) := pow_two q11EdgeS000G005082F00LogY
  have hBridge38 : (q11EdgeS000G005082F00LogY ^ 2) = N3.frac (943528371530583466489) (1277416540670453217714681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1277416540670453217714681 - (943528371530583466489 : Int) * 1) * (1277416540670453217714681 : Int) = (1276473012298922634248192 : Int) * 1 * 1277416540670453217714681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G005082F00LogY ^ 2)) = N3.frac (1276473012298922634248192) (1277416540670453217714681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4910904397993711843005663621340111970282723524310432038685048563765922236470212798275794397712660870842054593148360047413544876312984288049604409093924087429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1277416540670453217714681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4907277094383763712926151484382265474048957531366646821788233436791531495359195737467974582592484628977769041897239731723447601057317153807983420255217123328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1276473012298922634248192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (21672412811903920793203587324554965679643923355234291272312302295580953292407675822412951440793326479560186340037327184021758776252065413 : Int) * 1277416540670453217714681 * (4907277094383763712926151484382265474048957531366646821788233436791531495359195737467974582592484628977769041897239731723447601057317153807983420255217123328 : Int) = (21672412811903920793203587324554965679643923355234291272312302295580953292407675822412951440793326479560186340037327184021758776252065413 : Int) * 4910904397993711843005663621340111970282723524310432038685048563765922236470212798275794397712660870842054593148360047413544876312984288049604409093924087429 * (1276473012298922634248192 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogP6) / ((1 : Rat) - (q11EdgeS000G005082F00LogY ^ 2))) = N3.frac (21672412811903920793203587324554965679643923355234291272312302295580953292407675822412951440793326479560186340037327184021758776252065413) (4907277094383763712926151484382265474048957531366646821788233436791531495359195737467974582592484628977769041897239731723447601057317153807983420255217123328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4907277094383763712926151484382265474048957531366646821788233436791531495359195737467974582592484628977769041897239731723447601057317153807983420255217123328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2453638547191881856463075742191132737024478765683323410894116718395765747679597868733987291296242314488884520948619865861723800528658576903991710127608561664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (21672412811903920793203587324554965679643923355234291272312302295580953292407675822412951440793326479560186340037327184021758776252065413 : Int) * (2453638547191881856463075742191132737024478765683323410894116718395765747679597868733987291296242314488884520948619865861723800528658576903991710127608561664 : Int) = (21672412811903920793203587324554965679643923355234291272312302295580953292407675822412951440793326479560186340037327184021758776252065413 : Int) * 1 * 4907277094383763712926151484382265474048957531366646821788233436791531495359195737467974582592484628977769041897239731723447601057317153807983420255217123328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogP6) / ((1 : Rat) - (q11EdgeS000G005082F00LogY ^ 2)))) = N3.frac (21672412811903920793203587324554965679643923355234291272312302295580953292407675822412951440793326479560186340037327184021758776252065413) (2453638547191881856463075742191132737024478765683323410894116718395765747679597868733987291296242314488884520948619865861723800528658576903991710127608561664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G005082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G005082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G005082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G005082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1160945441643 : Int) * 549755813888 - (580472720821 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G005082F00LogUp - q11EdgeS000G005082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160945441642 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (580472720821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1160945441642 : Int) = (1 : Int) * 1099511627776 * (580472720821 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G005082F00LogUp - q11EdgeS000G005082F00LogDown) / q11EdgeS000G005082F00LogDown) = N3.frac (1) (1160945441642) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1480095280616332411152001140654994340283487160026288423013359395092824290639185838486998888073438945650573847016565016067034126948953965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2453638547191881856463075742191132737024478765683323410894116718395765747679597868733987291296242314488884520948619865861723800528658576903991710127608561664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (44983373365184500701823055273504100178782110704194262533058806503922372040792627593456433673764442432296216217391364207464936343025407243239848019006156963840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((80470712101078678007595191808134843199296661751300255344934021433563551749402754836873117612510506879484329327864289825874799231604792 : Int) * 2453638547191881856463075742191132737024478765683323410894116718395765747679597868733987291296242314488884520948619865861723800528658576903991710127608561664 - (21672412811903920793203587324554965679643923355234291272312302295580953292407675822412951440793326479560186340037327184021758776252065413 : Int) * 1480095280616332411152001140654994340283487160026288423013359395092824290639185838486998888073438945650573847016565016067034126948953965) * (44983373365184500701823055273504100178782110704194262533058806503922372040792627593456433673764442432296216217391364207464936343025407243239848019006156963840 : Int) = (2445683149464363471183993693998588961501693325449415627728970729119094993642873058168796369142851104377160836431018766187038923858673873027922580591392718287 : Int) * 1480095280616332411152001140654994340283487160026288423013359395092824290639185838486998888073438945650573847016565016067034126948953965 * 2453638547191881856463075742191132737024478765683323410894116718395765747679597868733987291296242314488884520948619865861723800528658576903991710127608561664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogP6) / ((1 : Rat) - (q11EdgeS000G005082F00LogY ^ 2))))) = N3.frac (2445683149464363471183993693998588961501693325449415627728970729119094993642873058168796369142851104377160836431018766187038923858673873027922580591392718287) (44983373365184500701823055273504100178782110704194262533058806503922372040792627593456433673764442432296216217391364207464936343025407243239848019006156963840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G005082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (44983373365184500701823055273504100178782110704194262533058806503922372040792627593456433673764442432296216217391364207464936343025407243239848019006156963840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4289948784368944235021882560110483186605654783648897412591820383445965961531889685960429541946834796170827504862915440317624697020092701267227937603584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2445683149464363471183993693998588961501693325449415627728970729119094993642873058168796369142851104377160836431018766187038923858673873027922580591392718287 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 44983373365184500701823055273504100178782110704194262533058806503922372040792627593456433673764442432296216217391364207464936343025407243239848019006156963840) * (4289948784368944235021882560110483186605654783648897412591820383445965961531889685960429541946834796170827504862915440317624697020092701267227937603584000000000000000000000 : Int) = (9153936234466866564510347738434216428461292432967048583802250720734279551361872798094080881297558344548097294089322903384726329059550595794530588219128996495775707954060959 : Int) * 44983373365184500701823055273504100178782110704194262533058806503922372040792627593456433673764442432296216217391364207464936343025407243239848019006156963840 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogP6) / ((1 : Rat) - (q11EdgeS000G005082F00LogY ^ 2))))) + ((q11EdgeS000G005082F00LogK : Rat) * L2.lo)) = N3.frac (9153936234466866564510347738434216428461292432967048583802250720734279551361872798094080881297558344548097294089322903384726329059550595794530588219128996495775707954060959) (4289948784368944235021882560110483186605654783648897412591820383445965961531889685960429541946834796170827504862915440317624697020092701267227937603584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1480095280616332411152001140654994340283487160026288423013359395092824290639185838486998888073438945650573847016565016067034126948953965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2453638547191881856463075742191132737024478765683323410894116718395765747679597868733987291296242314488884520948619865861723800528658576903991710127608561664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (134950120095553502105469165820512300536346332112582787599176419511767116122377882780369301021293327296888648652174092622394809029076221729719544057018470891520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((80470712101078678007595191808134843199296661751300255344934021433563551749402754836873117612510506879484329327864289825874799231604792 : Int) * 2453638547191881856463075742191132737024478765683323410894116718395765747679597868733987291296242314488884520948619865861723800528658576903991710127608561664 + (21672412811903920793203587324554965679643923355234291272312302295580953292407675822412951440793326479560186340037327184021758776252065413 : Int) * 1480095280616332411152001140654994340283487160026288423013359395092824290639185838486998888073438945650573847016565016067034126948953965) * (134950120095553502105469165820512300536346332112582787599176419511767116122377882780369301021293327296888648652174092622394809029076221729719544057018470891520 : Int) = (7337049448393090415935946491305198171757474582049293107947743756433057020882972427020293969593397653596907167780322211312737268980127609326161207161905350291 : Int) * 1480095280616332411152001140654994340283487160026288423013359395092824290639185838486998888073438945650573847016565016067034126948953965 * 2453638547191881856463075742191132737024478765683323410894116718395765747679597868733987291296242314488884520948619865861723800528658576903991710127608561664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogP6) / ((1 : Rat) - (q11EdgeS000G005082F00LogY ^ 2))))) = N3.frac (7337049448393090415935946491305198171757474582049293107947743756433057020882972427020293969593397653596907167780322211312737268980127609326161207161905350291) (134950120095553502105469165820512300536346332112582787599176419511767116122377882780369301021293327296888648652174092622394809029076221729719544057018470891520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (134950120095553502105469165820512300536346332112582787599176419511767116122377882780369301021293327296888648652174092622394809029076221729719544057018470891520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160945441642 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (134950120095553502105469165820512300536346332112582787599176419511767116122377882780369301021293327296888648652174092622394809029076221729719544057018470891520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7337049448393090415935946491305198171757474582049293107947743756433057020882972427020293969593397653596907167780322211312737268980127609326161207161905350291 : Int) * 1160945441642 + (1 : Int) * 134950120095553502105469165820512300536346332112582787599176419511767116122377882780369301021293327296888648652174092622394809029076221729719544057018470891520) * (134950120095553502105469165820512300536346332112582787599176419511767116122377882780369301021293327296888648652174092622394809029076221729719544057018470891520 : Int) = (7337049448509331985311235002013544148151858979042804837705893740928705795703873422907282808219555337628244945477637614587142826269556201215746021627451016851 : Int) * 134950120095553502105469165820512300536346332112582787599176419511767116122377882780369301021293327296888648652174092622394809029076221729719544057018470891520 * 1160945441642 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogP6) / ((1 : Rat) - (q11EdgeS000G005082F00LogY ^ 2))))) + ((q11EdgeS000G005082F00LogUp - q11EdgeS000G005082F00LogDown) / q11EdgeS000G005082F00LogDown)) = N3.frac (7337049448509331985311235002013544148151858979042804837705893740928705795703873422907282808219555337628244945477637614587142826269556201215746021627451016851) (134950120095553502105469165820512300536346332112582787599176419511767116122377882780369301021293327296888648652174092622394809029076221729719544057018470891520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G005082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (134950120095553502105469165820512300536346332112582787599176419511767116122377882780369301021293327296888648652174092622394809029076221729719544057018470891520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12869846353106832705065647680331449559816964350946692237775461150337897884595669057881288625840504388512482514588746320952874091060278103801683812810752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7337049448509331985311235002013544148151858979042804837705893740928705795703873422907282808219555337628244945477637614587142826269556201215746021627451016851 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 134950120095553502105469165820512300536346332112582787599176419511767116122377882780369301021293327296888648652174092622394809029076221729719544057018470891520) * (12869846353106832705065647680331449559816964350946692237775461150337897884595669057881288625840504388512482514588746320952874091060278103801683812810752000000000000000000000 : Int) = (27461808703411685353718202208099016717974665806377579968490494356369896566680679077240482680776805098879226721444953620920465074276778853042081250106272099119738950202958883 : Int) * 134950120095553502105469165820512300536346332112582787599176419511767116122377882780369301021293327296888648652174092622394809029076221729719544057018470891520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogP6) / ((1 : Rat) - (q11EdgeS000G005082F00LogY ^ 2))))) + ((q11EdgeS000G005082F00LogUp - q11EdgeS000G005082F00LogDown) / q11EdgeS000G005082F00LogDown)) + ((q11EdgeS000G005082F00LogK : Rat) * L2.hi)) = N3.frac (27461808703411685353718202208099016717974665806377579968490494356369896566680679077240482680776805098879226721444953620920465074276778853042081250106272099119738950202958883) (12869846353106832705065647680331449559816964350946692237775461150337897884595669057881288625840504388512482514588746320952874091060278103801683812810752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4289948784368944235021882560110483186605654783648897412591820383445965961531889685960429541946834796170827504862915440317624697020092701267227937603584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2346149065086 : Int) * 4289948784368944235021882560110483186605654783648897412591820383445965961531889685960429541946834796170827504862915440317624697020092701267227937603584000000000000000000000 ≤ (9153936234466866564510347738434216428461292432967048583802250720734279551361872798094080881297558344548097294089322903384726329059550595794530588219128996495775707954060959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2351724393502127126707257629977649561626689519864440494425831834301730765330750356537333075329987666669230148749612238636985585915833831128747035123524560368355659621597184 rfl
  have hInt114 : (9153936234466866564510347738434216428461292432967048583802250720734279551361872798094080881297558344548097294089322903384726329059550595794530588219128996495775707954060959 : Int) * 1099511627776 < ((2346149065086 : Int)+1) * 4289948784368944235021882560110483186605654783648897412591820383445965961531889685960429541946834796170827504862915440317624697020092701267227937603584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1938224390866817108314624930132833624978965263784456918165988549144235196201139329423096466616847129501597356113303201680639111104258870138480902480059439631644340378402815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogP6) / ((1 : Rat) - (q11EdgeS000G005082F00LogY ^ 2))))) + ((q11EdgeS000G005082F00LogK : Rat) * L2.lo))) = N3.frac (2346149065086) 1099511627776 := root129_rdn_cert (2346149065086 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12869846353106832705065647680331449559816964350946692237775461150337897884595669057881288625840504388512482514588746320952874091060278103801683812810752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2346149065088 : Int)-1) * 12869846353106832705065647680331449559816964350946692237775461150337897884595669057881288625840504388512482514588746320952874091060278103801683812810752000000000000000000000 < (27461808703411685353718202208099016717974665806377579968490494356369896566680679077240482680776805098879226721444953620920465074276778853042081250106272099119738950202958883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6374139104754329657506739117293323883830836194576156859657732306823198268309347998334837728313731496274663324089413522321484869735426848868890228901165869844727018928734207 rfl
  have hInt118 : (27461808703411685353718202208099016717974665806377579968490494356369896566680679077240482680776805098879226721444953620920465074276778853042081250106272099119738950202958883 : Int) * 1099511627776 ≤ (2346149065088 : Int) * 12869846353106832705065647680331449559816964350946692237775461150337897884595669057881288625840504388512482514588746320952874091060278103801683812810752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6495707248352503047558908563038125675986128156370535378117728843514699616286321059546450897526772892237819190499332798631389221324851254932793583909586130155272981071265792 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogP6) / ((1 : Rat) - (q11EdgeS000G005082F00LogY ^ 2))))) + ((q11EdgeS000G005082F00LogUp - q11EdgeS000G005082F00LogDown) / q11EdgeS000G005082F00LogDown)) + ((q11EdgeS000G005082F00LogK : Rat) * L2.hi))) = N3.frac (2346149065088) 1099511627776 := root129_rup_cert (2346149065088 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G005082F00LogPositive.lo = N3.frac (1173074532543) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G005082F00LogPositive.hi = N3.frac (18329289571) (8589934592) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2346149065086 : Int) * 549755813888 = (1173074532543 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogP6) / ((1 : Rat) - (q11EdgeS000G005082F00LogY ^ 2))))) + ((q11EdgeS000G005082F00LogK : Rat) * L2.lo))) = q11EdgeS000G005082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2346149065088 : Int) * 8589934592 = (18329289571 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082F00LogY * q11EdgeS000G005082F00LogP6) / ((1 : Rat) - (q11EdgeS000G005082F00LogY ^ 2))))) + ((q11EdgeS000G005082F00LogUp - q11EdgeS000G005082F00LogDown) / q11EdgeS000G005082F00LogDown)) + ((q11EdgeS000G005082F00LogK : Rat) * L2.hi))) = q11EdgeS000G005082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G005082F00LogValue : QI := ⟨((1173074532543 : Rat) / 549755813888), ((18329289571 : Rat) / 8589934592)⟩
theorem q11EdgeS000G005082F00LogValue_exact : logI q11EdgeS000G005082F00LogArgument = q11EdgeS000G005082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G005082F00LogArgument q11EdgeS000G005082F00LogK q11EdgeS000G005082F00LogPositive q11EdgeS000G005082F00LogValue q11EdgeS000G005082F00LogK_exact q11EdgeS000G005082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F00LogArgument = N3.frac (51558169344266202366005251339079391852361) (6103732857230893568861166513834025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6103732857230893568861166513834025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103732857230893568861166513834024999999 rfl
  have hInt7 : (0 : Int) * 6103732857230893568861166513834025000000 < (51558169344266202366005251339079391852361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51558169344266202366005251339079391852360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G005082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082F00LogPositive.lo = N3.frac (1173074532543) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G005082F00LogPositive.hi = N3.frac (18329289571) (8589934592) := rfl
  have hBridge11 : q11EdgeS000G005082F00LogValue.lo = N3.frac (1173074532543) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G005082F00LogValue.hi = N3.frac (18329289571) (8589934592) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1173074532543 : Int) * 549755813888 = (1173074532543 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G005082F00LogPositive.lo = q11EdgeS000G005082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (18329289571 : Int) * 8589934592 = (18329289571 : Int) * 8589934592 := rfl
  have hBridge20 : q11EdgeS000G005082F00LogPositive.hi = q11EdgeS000G005082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G005082F00AtanMagnitude : Rat := ((227062986317812810269 : Rat) / 754711006250000000)
def q11EdgeS000G005082F00AtanReduced : Rat := ((754711006250000000 : Rat) / 227062986317812810269)
def q11EdgeS000G005082F00AtanRatio : Rat := ((754711006250000000 : Rat) / 227062986317812810269)
def q11EdgeS000G005082F00AtanDown : Rat := ((3654552159 : Rat) / 1099511627776)
def q11EdgeS000G005082F00AtanUp : Rat := ((114204755 : Rat) / 34359738368)
def q11EdgeS000G005082F00AtanIndex : Nat := 0
theorem q11EdgeS000G005082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G005082F00AtanArgument = q11EdgeS000G005082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G005082F00AtanArgument = N3.frac (227062986317812810269) (754711006250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (0 : Int) * 754711006250000000 ≤ (227062986317812810269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227062986317812810269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G005082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G005082F00AtanMagnitude = N3.frac (227062986317812810269) (754711006250000000) := rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (227062986317812810269 : Int) * 754711006250000000 = (227062986317812810269 : Int) * 754711006250000000 := rfl
  have hBridge11 : q11EdgeS000G005082F00AtanArgument = q11EdgeS000G005082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G005082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G005082F00AtanMagnitude = q11EdgeS000G005082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G005082F00AtanMagnitude = N3.frac (227062986317812810269) (754711006250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (1 : Int) * 754711006250000000 < (227062986317812810269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226308275311562810268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G005082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (227062986317812810269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (227062986317812810269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 754711006250000000 * (227062986317812810269 : Int) = (754711006250000000 : Int) * 1 * (227062986317812810269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G005082F00AtanMagnitude) = N3.frac (754711006250000000) (227062986317812810269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G005082F00AtanReduced = N3.frac (754711006250000000) (227062986317812810269) := rfl
  have hInt14 : (227062986317812810269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (227062986317812810269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (754711006250000000 : Int) * 227062986317812810269 = (754711006250000000 : Int) * 227062986317812810269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G005082F00AtanMagnitude) = q11EdgeS000G005082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G005082F00AtanIndex_exact : atIdx q11EdgeS000G005082F00AtanReduced = q11EdgeS000G005082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G005082F00AtanReduced = N3.frac (754711006250000000) (227062986317812810269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (227062986317812810269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227062986317812810268 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (754711006250000000 : Int) * 8 < (1 : Int) * 227062986317812810269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221025298267812810268 rfl
  have hBridge13 : q11EdgeS000G005082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G005082F00AtanIndex]
theorem q11EdgeS000G005082F00AtanRatio_exact : (q11EdgeS000G005082F00AtanReduced - (q11EdgeS000G005082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G005082F00AtanReduced * ((q11EdgeS000G005082F00AtanIndex : Rat) / 4)) = q11EdgeS000G005082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G005082F00AtanReduced = N3.frac (754711006250000000) (227062986317812810269) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G005082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G005082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G005082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G005082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (227062986317812810269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227062986317812810269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((754711006250000000 : Int) * 1 - (0 : Int) * 227062986317812810269) * (227062986317812810269 : Int) = (754711006250000000 : Int) * 227062986317812810269 * 1 := rfl
  have hBridge16 : (q11EdgeS000G005082F00AtanReduced - ((q11EdgeS000G005082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (754711006250000000) (227062986317812810269) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (227062986317812810269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (754711006250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 227062986317812810269 * 1 := rfl
  have hBridge22 : (q11EdgeS000G005082F00AtanReduced * ((q11EdgeS000G005082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G005082F00AtanReduced * ((q11EdgeS000G005082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (227062986317812810269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (227062986317812810269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (754711006250000000 : Int) * 1 * (227062986317812810269 : Int) = (754711006250000000 : Int) * 227062986317812810269 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082F00AtanReduced - ((q11EdgeS000G005082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082F00AtanReduced * ((q11EdgeS000G005082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (754711006250000000) (227062986317812810269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G005082F00AtanRatio = N3.frac (754711006250000000) (227062986317812810269) := rfl
  have hInt35 : (227062986317812810269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (227062986317812810269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (754711006250000000 : Int) * 227062986317812810269 = (754711006250000000 : Int) * 227062986317812810269 := rfl
  have hBridge38 : ((q11EdgeS000G005082F00AtanReduced - ((q11EdgeS000G005082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082F00AtanReduced * ((q11EdgeS000G005082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G005082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G005082F00AtanDown_exact : rdn q11EdgeS000G005082F00AtanRatio = q11EdgeS000G005082F00AtanDown := by
  have hBridge1 : q11EdgeS000G005082F00AtanRatio = N3.frac (754711006250000000) (227062986317812810269) := rfl
  have hInt2 : 0 < (227062986317812810269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3654552159 : Int) * 227062986317812810269 ≤ (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105650143673568679229 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 < ((3654552159 : Int)+1) * 227062986317812810269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121412842644244131039 rfl
  have hBridge5 : (rdn q11EdgeS000G005082F00AtanRatio) = N3.frac (3654552159) 1099511627776 := root129_rdn_cert (3654552159 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082F00AtanDown = N3.frac (3654552159) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3654552159 : Int) * 1099511627776 = (3654552159 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G005082F00AtanRatio) = q11EdgeS000G005082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G005082F00AtanUp_exact : rup q11EdgeS000G005082F00AtanRatio = q11EdgeS000G005082F00AtanUp := by
  have hBridge1 : q11EdgeS000G005082F00AtanRatio = N3.frac (754711006250000000) (227062986317812810269) := rfl
  have hInt2 : 0 < (227062986317812810269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3654552160 : Int)-1) * 227062986317812810269 < (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105650143673568679228 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 ≤ (3654552160 : Int) * 227062986317812810269 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121412842644244131040 rfl
  have hBridge5 : (rup q11EdgeS000G005082F00AtanRatio) = N3.frac (3654552160) 1099511627776 := root129_rup_cert (3654552160 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082F00AtanUp = N3.frac (114204755) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3654552160 : Int) * 34359738368 = (114204755 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G005082F00AtanRatio) = q11EdgeS000G005082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G005082F00AtanH0 : Rat := ((994162542031350986541906564509441619559362241629521137015556414794645719277712357952238960308668680067821824170740267889437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G005082F00AtanH1 : Rat := ((822349557833824466190481336653091314717451441207904443394622997950066166547102407717779566273062249 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G005082F00AtanH2 : Rat := ((136046150427263959967449160742137150749958619676819279742822171630212165277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G005082F00AtanH3 : Rat := ((16076379872923429881392706222135835078388729365895 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G005082F00AtanH4 : Rat := ((13298063813997575257716407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G005082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082F00AtanP1 : Rat := ((13355751482851561281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G005082F00AtanP2 : Rat := ((178376097671691678006184293499298360961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G005082F00AtanP3 : Rat := ((2382346830983971056211249565828362873259389179063149551041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G005082F00AtanP4 : Rat := ((31818032220580889271417502576978188689055359713173029082504024404341048843521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G005082F00AtanP5 : Rat := ((424953731011441967064269346915302707845799105138365470888347641429389512034705907362194311310401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G005082F00AtanP6 : Rat := ((5675576423099369554121443466441635283178372998321935889314957051187623099221719861603020462987475036474679864183681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G005082F00AtanH6_exact : hsum (-q11EdgeS000G005082F00AtanDown ^ 2) 6 0 = q11EdgeS000G005082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G005082F00AtanDown = N3.frac (3654552159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3654552159 : Int) * (3654552159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13355751482851561281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F00AtanDown ^ 2) = (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) := pow_two q11EdgeS000G005082F00AtanDown
  have hBridge8 : (q11EdgeS000G005082F00AtanDown ^ 2) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F00AtanDown ^ 2)) = N3.frac (-13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G005082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G005082F00AtanH5_exact : hsum (-q11EdgeS000G005082F00AtanDown ^ 2) 5 1 = q11EdgeS000G005082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G005082F00AtanDown = N3.frac (3654552159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3654552159 : Int) * (3654552159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13355751482851561281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F00AtanDown ^ 2) = (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) := pow_two q11EdgeS000G005082F00AtanDown
  have hBridge8 : (q11EdgeS000G005082F00AtanDown ^ 2) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F00AtanDown ^ 2)) = N3.frac (-13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13355751482851561281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F00AtanDown ^ 2)) * q11EdgeS000G005082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082F00AtanDown ^ 2)) * q11EdgeS000G005082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082F00AtanDown ^ 2)) * q11EdgeS000G005082F00AtanH6)) = q11EdgeS000G005082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F00AtanDown ^ 2) 5 0 q11EdgeS000G005082F00AtanH6 q11EdgeS000G005082F00AtanH5 q11EdgeS000G005082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0462da0fe3d33f37 : q11EdgeS000G005082F00AtanH4 = N3.frac (13298063813997575257716407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G005082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F00AtanH4_exact : hsum (-q11EdgeS000G005082F00AtanDown ^ 2) 4 2 = q11EdgeS000G005082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G005082F00AtanDown = N3.frac (3654552159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3654552159 : Int) * (3654552159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13355751482851561281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F00AtanDown ^ 2) = (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) := pow_two q11EdgeS000G005082F00AtanDown
  have hBridge8 : (q11EdgeS000G005082F00AtanDown ^ 2) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F00AtanDown ^ 2)) = N3.frac (-13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F00AtanH4 = N3.frac (13298063813997575257716407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0462da0fe3d33f37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13355751482851561281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13355751482851561281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F00AtanDown ^ 2)) * q11EdgeS000G005082F00AtanH5) = N3.frac (-13355751482851561281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13355751482851561281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298063813997575257716407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082F00AtanDown ^ 2)) * q11EdgeS000G005082F00AtanH5)) = N3.frac (13298063813997575257716407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298063813997575257716407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298063813997575257716407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082F00AtanDown ^ 2)) * q11EdgeS000G005082F00AtanH5)) = q11EdgeS000G005082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F00AtanDown ^ 2) 4 1 q11EdgeS000G005082F00AtanH5 q11EdgeS000G005082F00AtanH4 q11EdgeS000G005082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ff51169fdf1bc5f6 : q11EdgeS000G005082F00AtanH3 = N3.frac (16076379872923429881392706222135835078388729365895) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G005082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F00AtanH3_exact : hsum (-q11EdgeS000G005082F00AtanDown ^ 2) 3 3 = q11EdgeS000G005082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G005082F00AtanDown = N3.frac (3654552159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3654552159 : Int) * (3654552159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13355751482851561281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F00AtanDown ^ 2) = (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) := pow_two q11EdgeS000G005082F00AtanDown
  have hBridge8 : (q11EdgeS000G005082F00AtanDown ^ 2) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F00AtanDown ^ 2)) = N3.frac (-13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F00AtanH3 = N3.frac (16076379872923429881392706222135835078388729365895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff51169fdf1bc5f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F00AtanH4 = N3.frac (13298063813997575257716407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0462da0fe3d33f37
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13355751482851561281 : Int) * (13298063813997575257716407 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-19733959500316978260991106182591118075515263 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F00AtanDown ^ 2)) * q11EdgeS000G005082F00AtanH4) = N3.frac (-19733959500316978260991106182591118075515263) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-19733959500316978260991106182591118075515263 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076379872923429881392706222135835078388729365895 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082F00AtanDown ^ 2)) * q11EdgeS000G005082F00AtanH4)) = N3.frac (16076379872923429881392706222135835078388729365895) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076379872923429881392706222135835078388729365895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076379872923429881392706222135835078388729365895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082F00AtanDown ^ 2)) * q11EdgeS000G005082F00AtanH4)) = q11EdgeS000G005082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F00AtanDown ^ 2) 3 2 q11EdgeS000G005082F00AtanH4 q11EdgeS000G005082F00AtanH3 q11EdgeS000G005082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_87b248eb101d0da2 : q11EdgeS000G005082F00AtanH2 = N3.frac (136046150427263959967449160742137150749958619676819279742822171630212165277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G005082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F00AtanH2_exact : hsum (-q11EdgeS000G005082F00AtanDown ^ 2) 2 4 = q11EdgeS000G005082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G005082F00AtanDown = N3.frac (3654552159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3654552159 : Int) * (3654552159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13355751482851561281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F00AtanDown ^ 2) = (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) := pow_two q11EdgeS000G005082F00AtanDown
  have hBridge8 : (q11EdgeS000G005082F00AtanDown ^ 2) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F00AtanDown ^ 2)) = N3.frac (-13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F00AtanH2 = N3.frac (136046150427263959967449160742137150749958619676819279742822171630212165277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87b248eb101d0da2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F00AtanH3 = N3.frac (16076379872923429881392706222135835078388729365895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff51169fdf1bc5f6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13355751482851561281 : Int) * (16076379872923429881392706222135835078388729365895 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-214712134326682092949363013514993751528076520676006508301173863911495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F00AtanDown ^ 2)) * q11EdgeS000G005082F00AtanH3) = N3.frac (-214712134326682092949363013514993751528076520676006508301173863911495) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-214712134326682092949363013514993751528076520676006508301173863911495 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136046150427263959967449160742137150749958619676819279742822171630212165277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082F00AtanDown ^ 2)) * q11EdgeS000G005082F00AtanH3)) = N3.frac (136046150427263959967449160742137150749958619676819279742822171630212165277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136046150427263959967449160742137150749958619676819279742822171630212165277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136046150427263959967449160742137150749958619676819279742822171630212165277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082F00AtanDown ^ 2)) * q11EdgeS000G005082F00AtanH3)) = q11EdgeS000G005082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F00AtanDown ^ 2) 2 3 q11EdgeS000G005082F00AtanH3 q11EdgeS000G005082F00AtanH2 q11EdgeS000G005082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_01b425d19bc3e50c : q11EdgeS000G005082F00AtanH1 = N3.frac (822349557833824466190481336653091314717451441207904443394622997950066166547102407717779566273062249) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G005082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F00AtanH1_exact : hsum (-q11EdgeS000G005082F00AtanDown ^ 2) 1 5 = q11EdgeS000G005082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G005082F00AtanDown = N3.frac (3654552159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3654552159 : Int) * (3654552159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13355751482851561281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F00AtanDown ^ 2) = (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) := pow_two q11EdgeS000G005082F00AtanDown
  have hBridge8 : (q11EdgeS000G005082F00AtanDown ^ 2) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F00AtanDown ^ 2)) = N3.frac (-13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F00AtanH1 = N3.frac (822349557833824466190481336653091314717451441207904443394622997950066166547102407717779566273062249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01b425d19bc3e50c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F00AtanH2 = N3.frac (136046150427263959967449160742137150749958619676819279742822171630212165277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87b248eb101d0da2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13355751482851561281 : Int) * (136046150427263959967449160742137150749958619676819279742822171630212165277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1816998575305177200673407395416468196599966468957678329340353829475959481401347020279065839837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F00AtanDown ^ 2)) * q11EdgeS000G005082F00AtanH2) = N3.frac (-1816998575305177200673407395416468196599966468957678329340353829475959481401347020279065839837) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1816998575305177200673407395416468196599966468957678329340353829475959481401347020279065839837 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822349557833824466190481336653091314717451441207904443394622997950066166547102407717779566273062249 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082F00AtanDown ^ 2)) * q11EdgeS000G005082F00AtanH2)) = N3.frac (822349557833824466190481336653091314717451441207904443394622997950066166547102407717779566273062249) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822349557833824466190481336653091314717451441207904443394622997950066166547102407717779566273062249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822349557833824466190481336653091314717451441207904443394622997950066166547102407717779566273062249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082F00AtanDown ^ 2)) * q11EdgeS000G005082F00AtanH2)) = q11EdgeS000G005082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F00AtanDown ^ 2) 1 4 q11EdgeS000G005082F00AtanH2 q11EdgeS000G005082F00AtanH1 q11EdgeS000G005082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f72c91314321e71a : q11EdgeS000G005082F00AtanH0 = N3.frac (994162542031350986541906564509441619559362241629521137015556414794645719277712357952238960308668680067821824170740267889437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G005082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F00AtanH0_exact : hsum (-q11EdgeS000G005082F00AtanDown ^ 2) 0 6 = q11EdgeS000G005082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G005082F00AtanDown = N3.frac (3654552159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3654552159 : Int) * (3654552159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13355751482851561281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F00AtanDown ^ 2) = (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) := pow_two q11EdgeS000G005082F00AtanDown
  have hBridge8 : (q11EdgeS000G005082F00AtanDown ^ 2) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F00AtanDown ^ 2)) = N3.frac (-13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F00AtanH0 = N3.frac (994162542031350986541906564509441619559362241629521137015556414794645719277712357952238960308668680067821824170740267889437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f72c91314321e71a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F00AtanH1 = N3.frac (822349557833824466190481336653091314717451441207904443394622997950066166547102407717779566273062249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01b425d19bc3e50c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13355751482851561281 : Int) * (822349557833824466190481336653091314717451441207904443394622997950066166547102407717779566273062249 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3661032108820475622316711717952057574488609729915424247437473503615198771501980174500704184385035000897038767517060323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F00AtanDown ^ 2)) * q11EdgeS000G005082F00AtanH1) = N3.frac (-3661032108820475622316711717952057574488609729915424247437473503615198771501980174500704184385035000897038767517060323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3661032108820475622316711717952057574488609729915424247437473503615198771501980174500704184385035000897038767517060323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994162542031350986541906564509441619559362241629521137015556414794645719277712357952238960308668680067821824170740267889437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082F00AtanDown ^ 2)) * q11EdgeS000G005082F00AtanH1)) = N3.frac (994162542031350986541906564509441619559362241629521137015556414794645719277712357952238960308668680067821824170740267889437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994162542031350986541906564509441619559362241629521137015556414794645719277712357952238960308668680067821824170740267889437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994162542031350986541906564509441619559362241629521137015556414794645719277712357952238960308668680067821824170740267889437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082F00AtanDown ^ 2)) * q11EdgeS000G005082F00AtanH1)) = q11EdgeS000G005082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F00AtanDown ^ 2) 0 5 q11EdgeS000G005082F00AtanH1 q11EdgeS000G005082F00AtanH0 q11EdgeS000G005082F00AtanH1_exact hBridge33
theorem q11EdgeS000G005082F00AtanP0_exact : (q11EdgeS000G005082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G005082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G005082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e9be64d20ec613c6 : q11EdgeS000G005082F00AtanP1 = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G005082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F00AtanP1_exact : (q11EdgeS000G005082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G005082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G005082F00AtanP1 = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e9be64d20ec613c6
  have hBridge2 : q11EdgeS000G005082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082F00AtanDown = N3.frac (3654552159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3654552159 : Int) * (3654552159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13355751482851561281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F00AtanDown ^ 2) = (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) := pow_two q11EdgeS000G005082F00AtanDown
  have hBridge10 : (q11EdgeS000G005082F00AtanDown ^ 2) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13355751482851561281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13355751482851561281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F00AtanP0 * (q11EdgeS000G005082F00AtanDown ^ 2)) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13355751482851561281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13355751482851561281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F00AtanP0 * (q11EdgeS000G005082F00AtanDown ^ 2)) = q11EdgeS000G005082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F00AtanDown ^ 2) 0 q11EdgeS000G005082F00AtanP0 q11EdgeS000G005082F00AtanP1 q11EdgeS000G005082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_240383dbbcaf61b1 : q11EdgeS000G005082F00AtanP2 = N3.frac (178376097671691678006184293499298360961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G005082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F00AtanP2_exact : (q11EdgeS000G005082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G005082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G005082F00AtanP2 = N3.frac (178376097671691678006184293499298360961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_240383dbbcaf61b1
  have hBridge2 : q11EdgeS000G005082F00AtanP1 = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e9be64d20ec613c6
  have hBridge3 : q11EdgeS000G005082F00AtanDown = N3.frac (3654552159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3654552159 : Int) * (3654552159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13355751482851561281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F00AtanDown ^ 2) = (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) := pow_two q11EdgeS000G005082F00AtanDown
  have hBridge10 : (q11EdgeS000G005082F00AtanDown ^ 2) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13355751482851561281 : Int) * (13355751482851561281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (178376097671691678006184293499298360961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F00AtanP1 * (q11EdgeS000G005082F00AtanDown ^ 2)) = N3.frac (178376097671691678006184293499298360961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178376097671691678006184293499298360961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (178376097671691678006184293499298360961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F00AtanP1 * (q11EdgeS000G005082F00AtanDown ^ 2)) = q11EdgeS000G005082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F00AtanDown ^ 2) 1 q11EdgeS000G005082F00AtanP1 q11EdgeS000G005082F00AtanP2 q11EdgeS000G005082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2e114bd0fc55768d : q11EdgeS000G005082F00AtanP3 = N3.frac (2382346830983971056211249565828362873259389179063149551041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G005082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F00AtanP3_exact : (q11EdgeS000G005082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G005082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G005082F00AtanP3 = N3.frac (2382346830983971056211249565828362873259389179063149551041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e114bd0fc55768d
  have hBridge2 : q11EdgeS000G005082F00AtanP2 = N3.frac (178376097671691678006184293499298360961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_240383dbbcaf61b1
  have hBridge3 : q11EdgeS000G005082F00AtanDown = N3.frac (3654552159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3654552159 : Int) * (3654552159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13355751482851561281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F00AtanDown ^ 2) = (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) := pow_two q11EdgeS000G005082F00AtanDown
  have hBridge10 : (q11EdgeS000G005082F00AtanDown ^ 2) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (178376097671691678006184293499298360961 : Int) * (13355751482851561281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2382346830983971056211249565828362873259389179063149551041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F00AtanP2 * (q11EdgeS000G005082F00AtanDown ^ 2)) = N3.frac (2382346830983971056211249565828362873259389179063149551041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2382346830983971056211249565828362873259389179063149551041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2382346830983971056211249565828362873259389179063149551041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F00AtanP2 * (q11EdgeS000G005082F00AtanDown ^ 2)) = q11EdgeS000G005082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F00AtanDown ^ 2) 2 q11EdgeS000G005082F00AtanP2 q11EdgeS000G005082F00AtanP3 q11EdgeS000G005082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f5ad07020e57a01f : q11EdgeS000G005082F00AtanP4 = N3.frac (31818032220580889271417502576978188689055359713173029082504024404341048843521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G005082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F00AtanP4_exact : (q11EdgeS000G005082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G005082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G005082F00AtanP4 = N3.frac (31818032220580889271417502576978188689055359713173029082504024404341048843521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f5ad07020e57a01f
  have hBridge2 : q11EdgeS000G005082F00AtanP3 = N3.frac (2382346830983971056211249565828362873259389179063149551041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e114bd0fc55768d
  have hBridge3 : q11EdgeS000G005082F00AtanDown = N3.frac (3654552159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3654552159 : Int) * (3654552159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13355751482851561281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F00AtanDown ^ 2) = (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) := pow_two q11EdgeS000G005082F00AtanDown
  have hBridge10 : (q11EdgeS000G005082F00AtanDown ^ 2) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2382346830983971056211249565828362873259389179063149551041 : Int) * (13355751482851561281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (31818032220580889271417502576978188689055359713173029082504024404341048843521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F00AtanP3 * (q11EdgeS000G005082F00AtanDown ^ 2)) = N3.frac (31818032220580889271417502576978188689055359713173029082504024404341048843521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31818032220580889271417502576978188689055359713173029082504024404341048843521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (31818032220580889271417502576978188689055359713173029082504024404341048843521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F00AtanP3 * (q11EdgeS000G005082F00AtanDown ^ 2)) = q11EdgeS000G005082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F00AtanDown ^ 2) 3 q11EdgeS000G005082F00AtanP3 q11EdgeS000G005082F00AtanP4 q11EdgeS000G005082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f41aaf1358f23636 : q11EdgeS000G005082F00AtanP5 = N3.frac (424953731011441967064269346915302707845799105138365470888347641429389512034705907362194311310401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G005082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F00AtanP5_exact : (q11EdgeS000G005082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G005082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G005082F00AtanP5 = N3.frac (424953731011441967064269346915302707845799105138365470888347641429389512034705907362194311310401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f41aaf1358f23636
  have hBridge2 : q11EdgeS000G005082F00AtanP4 = N3.frac (31818032220580889271417502576978188689055359713173029082504024404341048843521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f5ad07020e57a01f
  have hBridge3 : q11EdgeS000G005082F00AtanDown = N3.frac (3654552159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3654552159 : Int) * (3654552159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13355751482851561281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F00AtanDown ^ 2) = (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) := pow_two q11EdgeS000G005082F00AtanDown
  have hBridge10 : (q11EdgeS000G005082F00AtanDown ^ 2) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31818032220580889271417502576978188689055359713173029082504024404341048843521 : Int) * (13355751482851561281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (424953731011441967064269346915302707845799105138365470888347641429389512034705907362194311310401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F00AtanP4 * (q11EdgeS000G005082F00AtanDown ^ 2)) = N3.frac (424953731011441967064269346915302707845799105138365470888347641429389512034705907362194311310401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (424953731011441967064269346915302707845799105138365470888347641429389512034705907362194311310401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (424953731011441967064269346915302707845799105138365470888347641429389512034705907362194311310401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F00AtanP4 * (q11EdgeS000G005082F00AtanDown ^ 2)) = q11EdgeS000G005082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F00AtanDown ^ 2) 4 q11EdgeS000G005082F00AtanP4 q11EdgeS000G005082F00AtanP5 q11EdgeS000G005082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0cae7f9103c2a8f5 : q11EdgeS000G005082F00AtanP6 = N3.frac (5675576423099369554121443466441635283178372998321935889314957051187623099221719861603020462987475036474679864183681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G005082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F00AtanP6_exact : (q11EdgeS000G005082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G005082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G005082F00AtanP6 = N3.frac (5675576423099369554121443466441635283178372998321935889314957051187623099221719861603020462987475036474679864183681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0cae7f9103c2a8f5
  have hBridge2 : q11EdgeS000G005082F00AtanP5 = N3.frac (424953731011441967064269346915302707845799105138365470888347641429389512034705907362194311310401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f41aaf1358f23636
  have hBridge3 : q11EdgeS000G005082F00AtanDown = N3.frac (3654552159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3654552159 : Int) * (3654552159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13355751482851561281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F00AtanDown ^ 2) = (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanDown) := pow_two q11EdgeS000G005082F00AtanDown
  have hBridge10 : (q11EdgeS000G005082F00AtanDown ^ 2) = N3.frac (13355751482851561281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (424953731011441967064269346915302707845799105138365470888347641429389512034705907362194311310401 : Int) * (13355751482851561281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5675576423099369554121443466441635283178372998321935889314957051187623099221719861603020462987475036474679864183681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F00AtanP5 * (q11EdgeS000G005082F00AtanDown ^ 2)) = N3.frac (5675576423099369554121443466441635283178372998321935889314957051187623099221719861603020462987475036474679864183681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5675576423099369554121443466441635283178372998321935889314957051187623099221719861603020462987475036474679864183681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5675576423099369554121443466441635283178372998321935889314957051187623099221719861603020462987475036474679864183681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F00AtanP5 * (q11EdgeS000G005082F00AtanDown ^ 2)) = q11EdgeS000G005082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F00AtanDown ^ 2) 5 q11EdgeS000G005082F00AtanP5 q11EdgeS000G005082F00AtanP6 q11EdgeS000G005082F00AtanP5_exact hBridge19
def q11EdgeS000G005082F00AtanSeries : QI := ⟨((57099797214941321456876243698315784529865867832645079639033246947717954269283370541689845730828265724461120959568982463574163469601660157595305129556173398689 : Rat) / (5005 * 2 ^ 520)), ((57099797230565672951207784816396649766335032812742989452269157713917190028764162139802416441748653471457629311029650418554931300686447777555937447105916034399 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G005082F00AtanShifted : QI := ⟨((57099797214941321456876243698315784529865867832645079639033246947717954269283370541689845730828265724461120959568982463574163469601660157595305129556173398689 : Rat) / (5005 * 2 ^ 520)), ((57099797230565672951207784816396649766335032812742989452269157713917190028764162139802416441748653471457629311029650418554931300686447777555937447105916034399 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G005082F00AtanPositive : QI := ⟨((513608085097306249898004501037551690580231039529800735724908977064144150077830208124794417813995854936137342942928698241924732455344438312822954413177761909468751339235406173 : Rat) / (95462799072265625 * 2 ^ 520)), ((513608085097604260754255785099755386245498606186458981621140050824353087621594875933921685266105831878184081297711510705191757218973792634420056028938492598353769354696232611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G005082F00AtanValue : QI := ⟨((430863571869 : Rat) / 274877906944), ((861727143739 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ef3d0f6394972e8e : q11EdgeS000G005082F00AtanSeries.lo = N3.frac (57099797214941321456876243698315784529865867832645079639033246947717954269283370541689845730828265724461120959568982463574163469601660157595305129556173398689) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9054167ce475b712 : q11EdgeS000G005082F00AtanSeries.hi = N3.frac (57099797230565672951207784816396649766335032812742989452269157713917190028764162139802416441748653471457629311029650418554931300686447777555937447105916034399) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F00AtanSeries_exact : atser q11EdgeS000G005082F00AtanRatio = q11EdgeS000G005082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G005082F00AtanRatio q11EdgeS000G005082F00AtanDown q11EdgeS000G005082F00AtanUp q11EdgeS000G005082F00AtanH0 q11EdgeS000G005082F00AtanP6 q11EdgeS000G005082F00AtanSeries
    q11EdgeS000G005082F00AtanDown_exact q11EdgeS000G005082F00AtanUp_exact q11EdgeS000G005082F00AtanH0_exact q11EdgeS000G005082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F00AtanDown = N3.frac (3654552159) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G005082F00AtanUp = N3.frac (114204755) (34359738368) := rfl
  have hBridge6 : q11EdgeS000G005082F00AtanH0 = N3.frac (994162542031350986541906564509441619559362241629521137015556414794645719277712357952238960308668680067821824170740267889437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f72c91314321e71a
  have hBridge7 : q11EdgeS000G005082F00AtanP6 = N3.frac (5675576423099369554121443466441635283178372998321935889314957051187623099221719861603020462987475036474679864183681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0cae7f9103c2a8f5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (3654552159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3654552159 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G005082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3654552159 : Int) * (994162542031350986541906564509441619559362241629521137015556414794645719277712357952238960308668680067821824170740267889437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (3633218864377601993553504579304252646645123908810246149416336512274072055026471618335335711279960431157538513950497230643580361644483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanH0) = N3.frac (3633218864377601993553504579304252646645123908810246149416336512274072055026471618335335711279960431157538513950497230643580361644483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3654552159 : Int) * (5675576423099369554121443466441635283178372998321935889314957051187623099221719861603020462987475036474679864183681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (20741690070607298475553388568480722271630099423124734181355561322410001511339007539914499633932056484507145046486298171117279 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanP6) = N3.frac (20741690070607298475553388568480722271630099423124734181355561322410001511339007539914499633932056484507145046486298171117279) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (20741690070607298475553388568480722271630099423124734181355561322410001511339007539914499633932056484507145046486298171117279 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (20741690070607298475553388568480722271630099423124734181355561322410001511339007539914499633932056484507145046486298171117279 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanP6) / (13 : Rat)) = N3.frac (20741690070607298475553388568480722271630099423124734181355561322410001511339007539914499633932056484507145046486298171117279) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3633218864377601993553504579304252646645123908810246149416336512274072055026471618335335711279960431157538513950497230643580361644483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (20741690070607298475553388568480722271630099423124734181355561322410001511339007539914499633932056484507145046486298171117279 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (57099797214941321456876243698315784529865867832645079639033246947717954269283370541689845730828265724461120959568982463574163469601660157595305129556173398689 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanH0) - ((q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanP6) / (13 : Rat))) = N3.frac (57099797214941321456876243698315784529865867832645079639033246947717954269283370541689845730828265724461120959568982463574163469601660157595305129556173398689) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3633218864377601993553504579304252646645123908810246149416336512274072055026471618335335711279960431157538513950497230643580361644483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (20741690070607298475553388568480722271630099423124734181355561322410001511339007539914499633932056484507145046486298171117279 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (57099797214941321456876243698331755631220235452471255748230977103867109445839176587009489513046521425624851995374716628292291153094730659281099579147933703519 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanH0) + ((q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanP6) / (13 : Rat))) = N3.frac (57099797214941321456876243698331755631220235452471255748230977103867109445839176587009489513046521425624851995374716628292291153094730659281099579147933703519) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((114204755 : Int) * 1099511627776 - (3654552159 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G005082F00AtanUp - q11EdgeS000G005082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((57099797214941321456876243698331755631220235452471255748230977103867109445839176587009489513046521425624851995374716628292291153094730659281099579147933703519 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (57099797230565672951207784816396649766335032812742989452269157713917190028764162139802416441748653471457629311029650418554931300686447777555937447105916034399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanH0) + ((q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G005082F00AtanUp - q11EdgeS000G005082F00AtanDown)) = N3.frac (57099797230565672951207784816396649766335032812742989452269157713917190028764162139802416441748653471457629311029650418554931300686447777555937447105916034399) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G005082F00AtanSeries.lo = N3.frac (57099797214941321456876243698315784529865867832645079639033246947717954269283370541689845730828265724461120959568982463574163469601660157595305129556173398689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef3d0f6394972e8e
  have hBridge52 : q11EdgeS000G005082F00AtanSeries.hi = N3.frac (57099797230565672951207784816396649766335032812742989452269157713917190028764162139802416441748653471457629311029650418554931300686447777555937447105916034399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9054167ce475b712
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (57099797214941321456876243698315784529865867832645079639033246947717954269283370541689845730828265724461120959568982463574163469601660157595305129556173398689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (57099797214941321456876243698315784529865867832645079639033246947717954269283370541689845730828265724461120959568982463574163469601660157595305129556173398689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanH0) - ((q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanP6) / (13 : Rat))) = q11EdgeS000G005082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (57099797230565672951207784816396649766335032812742989452269157713917190028764162139802416441748653471457629311029650418554931300686447777555937447105916034399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (57099797230565672951207784816396649766335032812742989452269157713917190028764162139802416441748653471457629311029650418554931300686447777555937447105916034399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanH0) + ((q11EdgeS000G005082F00AtanDown * q11EdgeS000G005082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G005082F00AtanUp - q11EdgeS000G005082F00AtanDown)) = q11EdgeS000G005082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6f848becfa8ebd55 : q11EdgeS000G005082F00AtanShifted.lo = N3.frac (57099797214941321456876243698315784529865867832645079639033246947717954269283370541689845730828265724461120959568982463574163469601660157595305129556173398689) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a389e2519d96cff5 : q11EdgeS000G005082F00AtanShifted.hi = N3.frac (57099797230565672951207784816396649766335032812742989452269157713917190028764162139802416441748653471457629311029650418554931300686447777555937447105916034399) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F00AtanShifted_exact : atanS q11EdgeS000G005082F00AtanReduced = q11EdgeS000G005082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G005082F00AtanReduced q11EdgeS000G005082F00AtanRatio q11EdgeS000G005082F00AtanIndex q11EdgeS000G005082F00AtanSeries q11EdgeS000G005082F00AtanShifted
    q11EdgeS000G005082F00AtanIndex_exact q11EdgeS000G005082F00AtanRatio_exact q11EdgeS000G005082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F00AtanSeries.lo = N3.frac (57099797214941321456876243698315784529865867832645079639033246947717954269283370541689845730828265724461120959568982463574163469601660157595305129556173398689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef3d0f6394972e8e
  have hBridge5 : q11EdgeS000G005082F00AtanSeries.hi = N3.frac (57099797230565672951207784816396649766335032812742989452269157713917190028764162139802416441748653471457629311029650418554931300686447777555937447105916034399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9054167ce475b712
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (57099797214941321456876243698315784529865867832645079639033246947717954269283370541689845730828265724461120959568982463574163469601660157595305129556173398689 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (57099797214941321456876243698315784529865867832645079639033246947717954269283370541689845730828265724461120959568982463574163469601660157595305129556173398689 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G005082F00AtanSeries.lo) = N3.frac (57099797214941321456876243698315784529865867832645079639033246947717954269283370541689845730828265724461120959568982463574163469601660157595305129556173398689) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (57099797230565672951207784816396649766335032812742989452269157713917190028764162139802416441748653471457629311029650418554931300686447777555937447105916034399 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (57099797230565672951207784816396649766335032812742989452269157713917190028764162139802416441748653471457629311029650418554931300686447777555937447105916034399 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G005082F00AtanSeries.hi) = N3.frac (57099797230565672951207784816396649766335032812742989452269157713917190028764162139802416441748653471457629311029650418554931300686447777555937447105916034399) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G005082F00AtanShifted.lo = N3.frac (57099797214941321456876243698315784529865867832645079639033246947717954269283370541689845730828265724461120959568982463574163469601660157595305129556173398689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f848becfa8ebd55
  have hBridge17 : q11EdgeS000G005082F00AtanShifted.hi = N3.frac (57099797230565672951207784816396649766335032812742989452269157713917190028764162139802416441748653471457629311029650418554931300686447777555937447105916034399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a389e2519d96cff5
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (57099797214941321456876243698315784529865867832645079639033246947717954269283370541689845730828265724461120959568982463574163469601660157595305129556173398689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (57099797214941321456876243698315784529865867832645079639033246947717954269283370541689845730828265724461120959568982463574163469601660157595305129556173398689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G005082F00AtanSeries.lo) = q11EdgeS000G005082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (57099797230565672951207784816396649766335032812742989452269157713917190028764162139802416441748653471457629311029650418554931300686447777555937447105916034399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (57099797230565672951207784816396649766335032812742989452269157713917190028764162139802416441748653471457629311029650418554931300686447777555937447105916034399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G005082F00AtanSeries.hi) = q11EdgeS000G005082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G005082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e157af11a12251a4 : q11EdgeS000G005082F00AtanPositive.lo = N3.frac (513608085097306249898004501037551690580231039529800735724908977064144150077830208124794417813995854936137342942928698241924732455344438312822954413177761909468751339235406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca76498ca1b8b985 : q11EdgeS000G005082F00AtanPositive.hi = N3.frac (513608085097604260754255785099755386245498606186458981621140050824353087621594875933921685266105831878184081297711510705191757218973792634420056028938492598353769354696232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F00AtanPositive_exact : atanP q11EdgeS000G005082F00AtanMagnitude = q11EdgeS000G005082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G005082F00AtanMagnitude q11EdgeS000G005082F00AtanReduced q11EdgeS000G005082F00AtanShifted q11EdgeS000G005082F00AtanPositive
    q11EdgeS000G005082F00AtanReduced_exact q11EdgeS000G005082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F00AtanMagnitude = N3.frac (227062986317812810269) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (1 : Int) * 754711006250000000 < (227062986317812810269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226308275311562810268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G005082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G005082F00AtanShifted.lo = N3.frac (57099797214941321456876243698315784529865867832645079639033246947717954269283370541689845730828265724461120959568982463574163469601660157595305129556173398689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f848becfa8ebd55
  have hBridge24 : q11EdgeS000G005082F00AtanShifted.hi = N3.frac (57099797230565672951207784816396649766335032812742989452269157713917190028764162139802416441748653471457629311029650418554931300686447777555937447105916034399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a389e2519d96cff5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (57099797230565672951207784816396649766335032812742989452269157713917190028764162139802416441748653471457629311029650418554931300686447777555937447105916034399 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (513608085097306249898004501037551690580231039529800735724908977064144150077830208124794417813995854936137342942928698241924732455344438312822954413177761909468751339235406173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082F00AtanShifted.hi) = N3.frac (513608085097306249898004501037551690580231039529800735724908977064144150077830208124794417813995854936137342942928698241924732455344438312822954413177761909468751339235406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (57099797214941321456876243698315784529865867832645079639033246947717954269283370541689845730828265724461120959568982463574163469601660157595305129556173398689 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (513608085097604260754255785099755386245498606186458981621140050824353087621594875933921685266105831878184081297711510705191757218973792634420056028938492598353769354696232611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082F00AtanShifted.lo) = N3.frac (513608085097604260754255785099755386245498606186458981621140050824353087621594875933921685266105831878184081297711510705191757218973792634420056028938492598353769354696232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G005082F00AtanPositive.lo = N3.frac (513608085097306249898004501037551690580231039529800735724908977064144150077830208124794417813995854936137342942928698241924732455344438312822954413177761909468751339235406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e157af11a12251a4
  have hBridge46 : q11EdgeS000G005082F00AtanPositive.hi = N3.frac (513608085097604260754255785099755386245498606186458981621140050824353087621594875933921685266105831878184081297711510705191757218973792634420056028938492598353769354696232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca76498ca1b8b985
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (513608085097306249898004501037551690580231039529800735724908977064144150077830208124794417813995854936137342942928698241924732455344438312822954413177761909468751339235406173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (513608085097306249898004501037551690580231039529800735724908977064144150077830208124794417813995854936137342942928698241924732455344438312822954413177761909468751339235406173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082F00AtanShifted.hi) = q11EdgeS000G005082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (513608085097604260754255785099755386245498606186458981621140050824353087621594875933921685266105831878184081297711510705191757218973792634420056028938492598353769354696232611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (513608085097604260754255785099755386245498606186458981621140050824353087621594875933921685266105831878184081297711510705191757218973792634420056028938492598353769354696232611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082F00AtanShifted.lo) = q11EdgeS000G005082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G005082F00AtanValue_exact : atanI q11EdgeS000G005082F00AtanArgument = q11EdgeS000G005082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G005082F00AtanArgument q11EdgeS000G005082F00AtanMagnitude q11EdgeS000G005082F00AtanPositive q11EdgeS000G005082F00AtanValue
    q11EdgeS000G005082F00AtanMagnitude_exact q11EdgeS000G005082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F00AtanArgument = N3.frac (227062986317812810269) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (0 : Int) * 754711006250000000 ≤ (227062986317812810269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227062986317812810269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G005082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082F00AtanPositive.lo = N3.frac (513608085097306249898004501037551690580231039529800735724908977064144150077830208124794417813995854936137342942928698241924732455344438312822954413177761909468751339235406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e157af11a12251a4
  have hBridge10 : q11EdgeS000G005082F00AtanPositive.hi = N3.frac (513608085097604260754255785099755386245498606186458981621140050824353087621594875933921685266105831878184081297711510705191757218973792634420056028938492598353769354696232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca76498ca1b8b985
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1723454287476 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (513608085097306249898004501037551690580231039529800735724908977064144150077830208124794417813995854936137342942928698241924732455344438312822954413177761909468751339235406173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 249726010234657737202901326633540405977258099597055433988890590009707547681998172452405393280365649569579153037965069260942660953905890102632440980313634808901416527748661248 rfl
  have hInt13 : (513608085097306249898004501037551690580231039529800735724908977064144150077830208124794417813995854936137342942928698241924732455344438312822954413177761909468751339235406173 : Int) * 1099511627776 < ((1723454287476 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 77940389615746063985418962018902269159627769211855351438386875936715445338109750491409942961457356561224604043203693847079986426337237742005744631382902791098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G005082F00AtanPositive.lo) = N3.frac (1723454287476) 1099511627776 := root129_rdn_cert (1723454287476 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1723454287478 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (513608085097604260754255785099755386245498606186458981621140050824353087621594875933921685266105831878184081297711510705191757218973792634420056028938492598353769354696232611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 249726012036022820538332096582355172081262284686044542081263140671493696551319755724934930358178748977597722390862910955533025248752151846754951643741085887319828135344603135 rfl
  have hInt17 : (513608085097604260754255785099755386245498606186458981621140050824353087621594875933921685266105831878184081297711510705191757218973792634420056028938492598353769354696232611 : Int) * 1099511627776 ≤ (1723454287478 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 77940387814380980649988192070087503055623584122866243346014325274929296468788167218880405883644257153206034690305852152489622131490975997883233967955451712680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G005082F00AtanPositive.hi) = N3.frac (1723454287478) 1099511627776 := root129_rup_cert (1723454287478 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G005082F00AtanValue.lo = N3.frac (430863571869) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G005082F00AtanValue.hi = N3.frac (861727143739) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723454287476 : Int) * 274877906944 = (430863571869 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G005082F00AtanPositive.lo) = q11EdgeS000G005082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723454287478 : Int) * 549755813888 = (861727143739 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G005082F00AtanPositive.hi) = q11EdgeS000G005082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G005082F00 : EV := ⟨⟨((230448670353 : Rat) / 1099511627776), ((230448670357 : Rat) / 1099511627776)⟩, ⟨((1173074532543 : Rat) / 1099511627776), ((18329289571 : Rat) / 17179869184)⟩, ⟨((430863571869 : Rat) / 274877906944), ((861727143739 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G005082F00AtU_exact : edge q11EdgeS000G005082F00U q11EdgeS000G005082Y = q11EdgeS000G005082F00 := by
  refine q11Edge082_exact q11EdgeS000G005082F00U q11EdgeS000G005082Y q11EdgeS000G005082F00LogArgument q11EdgeS000G005082F00AtanArgument q11EdgeS000G005082F00LogValue q11EdgeS000G005082F00AtanValue q11EdgeS000G005082F00
    q11EdgeS000G005082F00LogArgument_exact q11EdgeS000G005082F00AtanArgument_exact q11EdgeS000G005082F00LogValue_exact q11EdgeS000G005082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F00U = N3.frac (227062986317812810269) (78126390273907405000) := rfl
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
  have hInt18 : (0 : Int) * 78126390273907405000 ≤ (227062986317812810269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227062986317812810269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G005082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15625278054781481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15625278054781480 rfl
  have hInt22 : (0 : Int) * 15625278054781481 ≤ (150942201250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150942201250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G005082F00LogValue.lo = N3.frac (1173074532543) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G005082F00LogValue.hi = N3.frac (18329289571) (8589934592) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1173074532543 : Int) * (1099511627776 : Int) = (1173074532543 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F00LogValue.lo) = N3.frac (1173074532543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (18329289571 : Int) * (17179869184 : Int) = (18329289571 : Int) * 2 * 8589934592 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F00LogValue.hi) = N3.frac (18329289571) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G005082F00AtanValue.lo = N3.frac (430863571869) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G005082F00AtanValue.hi = N3.frac (861727143739) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1173074532543 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73562904767 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F00LogValue.lo) - (1 : Rat)) = N3.frac (73562904767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (227062986317812810269 : Int) * (73562904767 : Int) * (85900874542326985371450081280000 : Int) = (16703412838607887757551086652323 : Int) * 78126390273907405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F00LogValue.lo) - (1 : Rat))) = N3.frac (16703412838607887757551086652323) (85900874542326985371450081280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268440232944771829285781504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (150942201250000 : Int) * (430863571869 : Int) * (268440232944771829285781504 : Int) = (4064718498521527289765625 : Int) * 15625278054781481 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G005082Y * q11EdgeS000G005082F00AtanValue.lo) = N3.frac (4064718498521527289765625) (268440232944771829285781504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268440232944771829285781504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((16703412838607887757551086652323 : Int) * 268440232944771829285781504 + (4064718498521527289765625 : Int) * 85900874542326985371450081280000) * (85900874542326985371450081280000 : Int) = (18004122758134776490276086652323 : Int) * 85900874542326985371450081280000 * 268440232944771829285781504 := rfl
  have hBridge57 : ((q11EdgeS000G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F00AtanValue.lo)) = N3.frac (18004122758134776490276086652323) (85900874542326985371450081280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((18329289571 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (1149420387 : Int) * 17179869184 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F00LogValue.hi) - (1 : Rat)) = N3.frac (1149420387) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1342201164723859146428907520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (227062986317812810269 : Int) * (1149420387 : Int) * (1342201164723859146428907520000 : Int) = (260990825606796105372951554103 : Int) * 78126390273907405000 * 17179869184 := rfl
  have hBridge67 : (q11EdgeS000G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F00LogValue.hi) - (1 : Rat))) = N3.frac (260990825606796105372951554103) (1342201164723859146428907520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536880465889543658571563008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (150942201250000 : Int) * (861727143739 : Int) * (536880465889543658571563008 : Int) = (8129436997052488467109375 : Int) * 15625278054781481 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G005082Y * q11EdgeS000G005082F00AtanValue.hi) = N3.frac (8129436997052488467109375) (536880465889543658571563008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1342201164723859146428907520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536880465889543658571563008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1342201164723859146428907520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((260990825606796105372951554103 : Int) * 536880465889543658571563008 + (8129436997052488467109375 : Int) * 1342201164723859146428907520000) * (1342201164723859146428907520000 : Int) = (281314418099427326540724991603 : Int) * 1342201164723859146428907520000 * 536880465889543658571563008 := rfl
  have hBridge77 : ((q11EdgeS000G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F00AtanValue.hi)) = N3.frac (281314418099427326540724991603) (1342201164723859146428907520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (85900874542326985371450081280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (230448670353 : Int) * 85900874542326985371450081280000 ≤ (18004122758134776490276086652323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36573647015843232253112009883648 rfl
  have hInt80 : (18004122758134776490276086652323 : Int) * 1099511627776 < ((230448670353 : Int)+1) * 85900874542326985371450081280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49327227526483753118338071396351 rfl
  have hBridge81 : (rdn ((q11EdgeS000G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F00AtanValue.lo))) = N3.frac (230448670353) 1099511627776 := root129_rdn_cert (230448670353 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1342201164723859146428907520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((230448670357 : Int)-1) * 1342201164723859146428907520000 < (281314418099427326540724991603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471703814637579006888984444927 rfl
  have hInt84 : (281314418099427326540724991603 : Int) * 1099511627776 ≤ (230448670357 : Int) * 1342201164723859146428907520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 870497350086280139539923075072 rfl
  have hBridge85 : (rup ((q11EdgeS000G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F00AtanValue.hi))) = N3.frac (230448670357) 1099511627776 := root129_rup_cert (230448670357 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G005082F00.g.lo = N3.frac (230448670353) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (230448670353 : Int) * 1099511627776 = (230448670353 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F00AtanValue.lo))) = q11EdgeS000G005082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G005082F00.g.hi = N3.frac (230448670357) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (230448670357 : Int) * 1099511627776 = (230448670357 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F00AtanValue.hi))) = q11EdgeS000G005082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G005082F00.l.lo = N3.frac (1173074532543) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1173074532543 : Int) * 1099511627776 = (1173074532543 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F00LogValue.lo) = q11EdgeS000G005082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G005082F00.l.hi = N3.frac (18329289571) (17179869184) := rfl
  have hInt102 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (18329289571 : Int) * 17179869184 = (18329289571 : Int) * 17179869184 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F00LogValue.hi) = q11EdgeS000G005082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G005082F00.a.lo = N3.frac (430863571869) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (430863571869 : Int) * 274877906944 = (430863571869 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G005082F00AtanValue.lo = q11EdgeS000G005082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G005082F00.a.hi = N3.frac (861727143739) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (861727143739 : Int) * 549755813888 = (861727143739 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G005082F00AtanValue.hi = q11EdgeS000G005082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G005082F00_exact : edge (q11EdgeS000G005082X + frequencyEdge 0) q11EdgeS000G005082Y = q11EdgeS000G005082F00 := by
  rw [q11EdgeS000G005082F00U_exact]
  exact q11EdgeS000G005082F00AtU_exact

end Li2Lean.P0.Q11Data
end
