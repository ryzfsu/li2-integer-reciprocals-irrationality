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
def q11EdgeS000G005082P04U : Rat := ((129404998475428554019 : Rat) / 78126390273907405000)
def q11EdgeS000G005082P04LogArgument : Rat := ((16746223219128621277514546400597201052361 : Rat) / 6103732857230893568861166513834025000000)
def q11EdgeS000G005082P04AtanArgument : Rat := ((129404998475428554019 : Rat) / 754711006250000000)
theorem q11EdgeS000G005082P04U_exact : q11EdgeS000G005082X - pinnedEdge 4 = q11EdgeS000G005082P04U := by
  have hBridge1 : q11EdgeS000G005082X = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187999791180859107769 : Int) * 32 - (24 : Int) * 78126390273907405000) * (78126390273907405000 : Int) = (129404998475428554019 : Int) * 78126390273907405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G005082X - pinnedEdge 4) = N3.frac (129404998475428554019) (78126390273907405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G005082P04U = N3.frac (129404998475428554019) (78126390273907405000) := rfl
  have hInt9 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (129404998475428554019 : Int) * 78126390273907405000 = (129404998475428554019 : Int) * 78126390273907405000 := rfl
  have hBridge12 : (q11EdgeS000G005082X - pinnedEdge 4) = q11EdgeS000G005082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G005082P04LogArgument_exact : q11EdgeS000G005082P04U ^ 2 + q11EdgeS000G005082Y ^ 2 = q11EdgeS000G005082P04LogArgument := by
  have hBridge1 : q11EdgeS000G005082P04U = N3.frac (129404998475428554019) (78126390273907405000) := rfl
  have hInt2 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129404998475428554019 : Int) * (129404998475428554019 : Int) * (6103732857230893568861166513834025000000 : Int) = (16745653630425666389975483900597201052361 : Int) * 78126390273907405000 * 78126390273907405000 := rfl
  have hBridge6 : (q11EdgeS000G005082P04U * q11EdgeS000G005082P04U) = N3.frac (16745653630425666389975483900597201052361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P04U ^ 2) = (q11EdgeS000G005082P04U * q11EdgeS000G005082P04U) := pow_two q11EdgeS000G005082P04U
  have hBridge8 : (q11EdgeS000G005082P04U ^ 2) = N3.frac (16745653630425666389975483900597201052361) (6103732857230893568861166513834025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((16745653630425666389975483900597201052361 : Int) * 244149314289235742754446660553361 + (22783548118195501562500000000 : Int) * 6103732857230893568861166513834025000000) * (6103732857230893568861166513834025000000 : Int) = (16746223219128621277514546400597201052361 : Int) * 6103732857230893568861166513834025000000 * 244149314289235742754446660553361 := rfl
  have hBridge21 : ((q11EdgeS000G005082P04U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = N3.frac (16746223219128621277514546400597201052361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G005082P04LogArgument = N3.frac (16746223219128621277514546400597201052361) (6103732857230893568861166513834025000000) := rfl
  have hInt23 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16746223219128621277514546400597201052361 : Int) * 6103732857230893568861166513834025000000 = (16746223219128621277514546400597201052361 : Int) * 6103732857230893568861166513834025000000 := rfl
  have hBridge26 : ((q11EdgeS000G005082P04U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = q11EdgeS000G005082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G005082P04AtanArgument_exact : q11EdgeS000G005082P04U / q11EdgeS000G005082Y = q11EdgeS000G005082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G005082P04U = N3.frac (129404998475428554019) (78126390273907405000) := rfl
  have hBridge2 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (150942201250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129404998475428554019 : Int) * 15625278054781481 * (754711006250000000 : Int) = (129404998475428554019 : Int) * 78126390273907405000 * (150942201250000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G005082P04U / q11EdgeS000G005082Y) = N3.frac (129404998475428554019) (754711006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G005082P04AtanArgument = N3.frac (129404998475428554019) (754711006250000000) := rfl
  have hInt10 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129404998475428554019 : Int) * 754711006250000000 = (129404998475428554019 : Int) * 754711006250000000 := rfl
  have hBridge13 : (q11EdgeS000G005082P04U / q11EdgeS000G005082Y) = q11EdgeS000G005082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G005082P04LogK : Int := 2
def q11EdgeS000G005082P04LogDown : Rat := ((754156005081 : Rat) / 1099511627776)
def q11EdgeS000G005082P04LogUp : Rat := ((377078002541 : Rat) / 549755813888)
def q11EdgeS000G005082P04LogY : Rat := ((-345355622695 : Rat) / 1853667632857)
theorem q11EdgeS000G005082P04LogK_exact : logRed q11EdgeS000G005082P04LogArgument = q11EdgeS000G005082P04LogK := by
  have hBridge1 : q11EdgeS000G005082P04LogArgument = N3.frac (16746223219128621277514546400597201052361) (6103732857230893568861166513834025000000) := rfl
  have hInt2 : (6103732857230893568861166513834025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2735833000810978901401009441141678821241 : Int) * 16746223219128621277514546400597201052361 + (-7506041170783508687632985985091041811168 : Int) * 6103732857230893568861166513834025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G005082P04LogArgument.num = (16746223219128621277514546400597201052361 : Int) ∧ q11EdgeS000G005082P04LogArgument.den = (6103732857230893568861166513834025000000 : Nat) := N3.canonical hInt2 (2735833000810978901401009441141678821241) (-7506041170783508687632985985091041811168) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16746223219128621277514546400597201052361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16746223219128621277514546400597201052361 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16746223219128621277514546400597201052361 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6103732857230893568861166513834025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6103732857230893568861166513834025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6103732857230893568861166513834025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12207465714461787137722333027668050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16746223219128621277514546400597201052361 : Int) * 1 * (12207465714461787137722333027668050000000 : Int) = (16746223219128621277514546400597201052361 : Int) * 6103732857230893568861166513834025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G005082P04LogArgument / pow2z (1 : Int)) = N3.frac (16746223219128621277514546400597201052361) (12207465714461787137722333027668050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12207465714461787137722333027668050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12207465714461787137722333027668049999999 rfl
  have hInt41 : (4 : Int) * 12207465714461787137722333027668050000000 < (16746223219128621277514546400597201052361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1408806799538715281654307091119403157082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G005082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G005082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G005082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16746223219128621277514546400597201052361 : Int) - (Nat.log2 6103732857230893568861166513834025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G005082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G005082P04LogDown_exact : rdn (q11EdgeS000G005082P04LogArgument / pow2z q11EdgeS000G005082P04LogK) = q11EdgeS000G005082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G005082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G005082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P04LogArgument = N3.frac (16746223219128621277514546400597201052361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24414931428923574275444666055336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16746223219128621277514546400597201052361 : Int) * 1 * (24414931428923574275444666055336100000000 : Int) = (16746223219128621277514546400597201052361 : Int) * 6103732857230893568861166513834025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P04LogArgument / pow2z q11EdgeS000G005082P04LogK) = N3.frac (16746223219128621277514546400597201052361) (24414931428923574275444666055336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24414931428923574275444666055336100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754156005081 : Int) * 24414931428923574275444666055336100000000 ≤ (16746223219128621277514546400597201052361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 803449517719073276510248828259217979136 rfl
  have hInt18 : (16746223219128621277514546400597201052361 : Int) * 1099511627776 < ((754156005081 : Int)+1) * 24414931428923574275444666055336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23611481911204500998934417227076882020863 rfl
  have hBridge19 : (rdn (q11EdgeS000G005082P04LogArgument / pow2z q11EdgeS000G005082P04LogK)) = N3.frac (754156005081) 1099511627776 := root129_rdn_cert (754156005081 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082P04LogDown = N3.frac (754156005081) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754156005081 : Int) * 1099511627776 = (754156005081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G005082P04LogArgument / pow2z q11EdgeS000G005082P04LogK)) = q11EdgeS000G005082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082P04LogUp_exact : rup (q11EdgeS000G005082P04LogArgument / pow2z q11EdgeS000G005082P04LogK) = q11EdgeS000G005082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G005082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G005082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P04LogArgument = N3.frac (16746223219128621277514546400597201052361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24414931428923574275444666055336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16746223219128621277514546400597201052361 : Int) * 1 * (24414931428923574275444666055336100000000 : Int) = (16746223219128621277514546400597201052361 : Int) * 6103732857230893568861166513834025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P04LogArgument / pow2z q11EdgeS000G005082P04LogK) = N3.frac (16746223219128621277514546400597201052361) (24414931428923574275444666055336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24414931428923574275444666055336100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754156005082 : Int)-1) * 24414931428923574275444666055336100000000 < (16746223219128621277514546400597201052361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 803449517719073276510248828259217979135 rfl
  have hInt18 : (16746223219128621277514546400597201052361 : Int) * 1099511627776 ≤ (754156005082 : Int) * 24414931428923574275444666055336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23611481911204500998934417227076882020864 rfl
  have hBridge19 : (rup (q11EdgeS000G005082P04LogArgument / pow2z q11EdgeS000G005082P04LogK)) = N3.frac (754156005082) 1099511627776 := root129_rup_cert (754156005082 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082P04LogUp = N3.frac (377078002541) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754156005082 : Int) * 549755813888 = (377078002541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G005082P04LogArgument / pow2z q11EdgeS000G005082P04LogK)) = q11EdgeS000G005082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082P04LogY_exact : logCoordinate q11EdgeS000G005082P04LogDown = q11EdgeS000G005082P04LogY := by
  have hBridge1 : q11EdgeS000G005082P04LogDown = N3.frac (754156005081) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((754156005081 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345355622695 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G005082P04LogDown - (1 : Rat)) = N3.frac (-345355622695) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((754156005081 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853667632857 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G005082P04LogDown + (1 : Rat)) = N3.frac (1853667632857) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345355622695 : Int) * 1099511627776 * (1853667632857 : Int) = (-345355622695 : Int) * 1099511627776 * (1853667632857 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G005082P04LogDown - (1 : Rat)) / (q11EdgeS000G005082P04LogDown + (1 : Rat))) = N3.frac (-345355622695) (1853667632857) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G005082P04LogDown = ((q11EdgeS000G005082P04LogDown - (1 : Rat)) / (q11EdgeS000G005082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G005082P04LogDown = N3.frac (-345355622695) (1853667632857) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G005082P04LogY = N3.frac (-345355622695) (1853667632857) := rfl
  have hInt23 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345355622695 : Int) * 1853667632857 = (-345355622695 : Int) * 1853667632857 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G005082P04LogDown = q11EdgeS000G005082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G005082P04LogH0 : Rat := ((335856757514275450306080754427328145959763446656229703757006492494191547226387906027036651564162702779630401906240349368966332 : Rat) / 331934124118750289731656704940170441190169890974186683099667546119222887535395160680328565395436717692284151143648662224363557)
def q11EdgeS000G005082P04LogH1 : Rat := ((32888544895974797909822907910386485688639397160375393300918496647928514093883013404471983620055830791 : Rat) / 96602456099991262974416005405867571926648953095613154078765588540319852319686377354281287464763794293)
def q11EdgeS000G005082P04LogH2 : Rat := ((28830522243492442614205634063883129072302471921580417782140928667170113275232 : Rat) / 140570580824226733217918822611686432519358542807794198395447933677116774701785)
def q11EdgeS000G005082P04LogH3 : Rat := ((1201313052002906153658328362419427469945853386525199 : Rat) / 8182023104177471414363216863103479371968573714057493)
def q11EdgeS000G005082P04LogH4 : Rat := ((38870355179261871997374164 : Rat) / 340172285617065700852262451)
def q11EdgeS000G005082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082P04LogP1 : Rat := ((119270506127051199063025 : Rat) / 3436083693101673745982449)
def q11EdgeS000G005082P04LogP2 : Rat := ((14225453631802957616449442464652404637922150625 : Rat) / 11806671145999237250163372096830417564168216037601)
def q11EdgeS000G005082P04LogP3 : Rat := ((1696677054552037388346508438237444607074050932467854157869892918140625 : Rat) / 40568710194582029788721160926893631318718194172523578180504454163670064849)
def q11EdgeS000G005082P04LogP4 : Rat := ((202363531030575956842564394207244447374916712529969793261296970245740612457375258025187890625 : Rat) / 139397483549770942243024538825205731495885935202904984240642984906666453563761006283234181045835201)
def q11EdgeS000G005082P04LogP5 : Rat := ((24136000767674025108109160155303624302838370481293189554865391332307673777622961461986385485076975591224576181640625 : Rat) / 478981420084776752859533484762150708788123940799692183405003674053712680426255643117357237222852406482372512472797492387249)
def q11EdgeS000G005082P04LogP6 : Rat := ((2878713027443377255819961014482130707286361179028467247103605089155777923209310769856163725427036671411922662175617922687462107207275390625 : Rat) / 1645820246851983913282146413711727098494028574432702865100944915669779708493840058308100464812195375996192986160897783407486854214565019675865392801)
theorem q11EdgeS000G005082P04LogH6_exact : hsum (q11EdgeS000G005082P04LogY ^ 2) 6 0 = q11EdgeS000G005082P04LogH6 := by
  have hBridge1 : q11EdgeS000G005082P04LogY = N3.frac (-345355622695) (1853667632857) := rfl
  have hInt2 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345355622695 : Int) * (-345355622695 : Int) * (3436083693101673745982449 : Int) = (119270506127051199063025 : Int) * 1853667632857 * 1853667632857 := rfl
  have hBridge6 : (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) = N3.frac (119270506127051199063025) (3436083693101673745982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P04LogY ^ 2) = (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) := pow_two q11EdgeS000G005082P04LogY
  have hBridge8 : (q11EdgeS000G005082P04LogY ^ 2) = N3.frac (119270506127051199063025) (3436083693101673745982449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G005082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G005082P04LogH5_exact : hsum (q11EdgeS000G005082P04LogY ^ 2) 5 1 = q11EdgeS000G005082P04LogH5 := by
  have hBridge1 : q11EdgeS000G005082P04LogY = N3.frac (-345355622695) (1853667632857) := rfl
  have hInt2 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345355622695 : Int) * (-345355622695 : Int) * (3436083693101673745982449 : Int) = (119270506127051199063025 : Int) * 1853667632857 * 1853667632857 := rfl
  have hBridge6 : (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) = N3.frac (119270506127051199063025) (3436083693101673745982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P04LogY ^ 2) = (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) := pow_two q11EdgeS000G005082P04LogY
  have hBridge8 : (q11EdgeS000G005082P04LogY ^ 2) = N3.frac (119270506127051199063025) (3436083693101673745982449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119270506127051199063025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3436083693101673745982449 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G005082P04LogY ^ 2) * q11EdgeS000G005082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082P04LogY ^ 2) * q11EdgeS000G005082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082P04LogY ^ 2) * q11EdgeS000G005082P04LogH6)) = q11EdgeS000G005082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P04LogY ^ 2) 5 0 q11EdgeS000G005082P04LogH6 q11EdgeS000G005082P04LogH5 q11EdgeS000G005082P04LogH6_exact hBridge32
theorem q11EdgeS000G005082P04LogH4_exact : hsum (q11EdgeS000G005082P04LogY ^ 2) 4 2 = q11EdgeS000G005082P04LogH4 := by
  have hBridge1 : q11EdgeS000G005082P04LogY = N3.frac (-345355622695) (1853667632857) := rfl
  have hInt2 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345355622695 : Int) * (-345355622695 : Int) * (3436083693101673745982449 : Int) = (119270506127051199063025 : Int) * 1853667632857 * 1853667632857 := rfl
  have hBridge6 : (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) = N3.frac (119270506127051199063025) (3436083693101673745982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P04LogY ^ 2) = (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) := pow_two q11EdgeS000G005082P04LogY
  have hBridge8 : (q11EdgeS000G005082P04LogY ^ 2) = N3.frac (119270506127051199063025) (3436083693101673745982449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P04LogH4 = N3.frac (38870355179261871997374164) (340172285617065700852262451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37796920624118411205806939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119270506127051199063025 : Int) * (1 : Int) * (37796920624118411205806939 : Int) = (119270506127051199063025 : Int) * 3436083693101673745982449 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G005082P04LogY ^ 2) * q11EdgeS000G005082P04LogH5) = N3.frac (119270506127051199063025) (37796920624118411205806939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37796920624118411205806939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (340172285617065700852262451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37796920624118411205806939 + (119270506127051199063025 : Int) * 9) * (340172285617065700852262451 : Int) = (38870355179261871997374164 : Int) * 9 * 37796920624118411205806939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082P04LogY ^ 2) * q11EdgeS000G005082P04LogH5)) = N3.frac (38870355179261871997374164) (340172285617065700852262451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (340172285617065700852262451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (340172285617065700852262451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38870355179261871997374164 : Int) * 340172285617065700852262451 = (38870355179261871997374164 : Int) * 340172285617065700852262451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082P04LogY ^ 2) * q11EdgeS000G005082P04LogH5)) = q11EdgeS000G005082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P04LogY ^ 2) 4 1 q11EdgeS000G005082P04LogH5 q11EdgeS000G005082P04LogH4 q11EdgeS000G005082P04LogH5_exact hBridge32
theorem q11EdgeS000G005082P04LogH3_exact : hsum (q11EdgeS000G005082P04LogY ^ 2) 3 3 = q11EdgeS000G005082P04LogH3 := by
  have hBridge1 : q11EdgeS000G005082P04LogY = N3.frac (-345355622695) (1853667632857) := rfl
  have hInt2 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345355622695 : Int) * (-345355622695 : Int) * (3436083693101673745982449 : Int) = (119270506127051199063025 : Int) * 1853667632857 * 1853667632857 := rfl
  have hBridge6 : (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) = N3.frac (119270506127051199063025) (3436083693101673745982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P04LogY ^ 2) = (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) := pow_two q11EdgeS000G005082P04LogY
  have hBridge8 : (q11EdgeS000G005082P04LogY ^ 2) = N3.frac (119270506127051199063025) (3436083693101673745982449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P04LogH3 = N3.frac (1201313052002906153658328362419427469945853386525199) (8182023104177471414363216863103479371968573714057493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P04LogH4 = N3.frac (38870355179261871997374164) (340172285617065700852262451) := rfl
  have hInt19 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (340172285617065700852262451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1168860443453924487766173837586211338852653387722499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119270506127051199063025 : Int) * (38870355179261871997374164 : Int) * (1168860443453924487766173837586211338852653387722499 : Int) = (4636086935568809413164932119030875870457142686100 : Int) * 3436083693101673745982449 * 340172285617065700852262451 := rfl
  have hBridge23 : ((q11EdgeS000G005082P04LogY ^ 2) * q11EdgeS000G005082P04LogH4) = N3.frac (4636086935568809413164932119030875870457142686100) (1168860443453924487766173837586211338852653387722499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1168860443453924487766173837586211338852653387722499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8182023104177471414363216863103479371968573714057493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1168860443453924487766173837586211338852653387722499 + (4636086935568809413164932119030875870457142686100 : Int) * 7) * (8182023104177471414363216863103479371968573714057493 : Int) = (1201313052002906153658328362419427469945853386525199 : Int) * 7 * 1168860443453924487766173837586211338852653387722499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082P04LogY ^ 2) * q11EdgeS000G005082P04LogH4)) = N3.frac (1201313052002906153658328362419427469945853386525199) (8182023104177471414363216863103479371968573714057493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8182023104177471414363216863103479371968573714057493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8182023104177471414363216863103479371968573714057493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1201313052002906153658328362419427469945853386525199 : Int) * 8182023104177471414363216863103479371968573714057493 = (1201313052002906153658328362419427469945853386525199 : Int) * 8182023104177471414363216863103479371968573714057493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082P04LogY ^ 2) * q11EdgeS000G005082P04LogH4)) = q11EdgeS000G005082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P04LogY ^ 2) 3 2 q11EdgeS000G005082P04LogH4 q11EdgeS000G005082P04LogH3 q11EdgeS000G005082P04LogH4_exact hBridge32
theorem q11EdgeS000G005082P04LogH2_exact : hsum (q11EdgeS000G005082P04LogY ^ 2) 2 4 = q11EdgeS000G005082P04LogH2 := by
  have hBridge1 : q11EdgeS000G005082P04LogY = N3.frac (-345355622695) (1853667632857) := rfl
  have hInt2 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345355622695 : Int) * (-345355622695 : Int) * (3436083693101673745982449 : Int) = (119270506127051199063025 : Int) * 1853667632857 * 1853667632857 := rfl
  have hBridge6 : (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) = N3.frac (119270506127051199063025) (3436083693101673745982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P04LogY ^ 2) = (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) := pow_two q11EdgeS000G005082P04LogY
  have hBridge8 : (q11EdgeS000G005082P04LogY ^ 2) = N3.frac (119270506127051199063025) (3436083693101673745982449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P04LogH2 = N3.frac (28830522243492442614205634063883129072302471921580417782140928667170113275232) (140570580824226733217918822611686432519358542807794198395447933677116774701785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P04LogH3 = N3.frac (1201313052002906153658328362419427469945853386525199) (8182023104177471414363216863103479371968573714057493) := rfl
  have hInt19 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8182023104177471414363216863103479371968573714057493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28114116164845346643583764522337286503871708561558839679089586735423354940357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119270506127051199063025 : Int) * (1201313052002906153658328362419427469945853386525199 : Int) * (28114116164845346643583764522337286503871708561558839679089586735423354940357 : Int) = (143281215729419194124373908309168513686152672004315620610268386349351666975 : Int) * 3436083693101673745982449 * 8182023104177471414363216863103479371968573714057493 := rfl
  have hBridge23 : ((q11EdgeS000G005082P04LogY ^ 2) * q11EdgeS000G005082P04LogH3) = N3.frac (143281215729419194124373908309168513686152672004315620610268386349351666975) (28114116164845346643583764522337286503871708561558839679089586735423354940357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28114116164845346643583764522337286503871708561558839679089586735423354940357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140570580824226733217918822611686432519358542807794198395447933677116774701785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28114116164845346643583764522337286503871708561558839679089586735423354940357 + (143281215729419194124373908309168513686152672004315620610268386349351666975 : Int) * 5) * (140570580824226733217918822611686432519358542807794198395447933677116774701785 : Int) = (28830522243492442614205634063883129072302471921580417782140928667170113275232 : Int) * 5 * 28114116164845346643583764522337286503871708561558839679089586735423354940357 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082P04LogY ^ 2) * q11EdgeS000G005082P04LogH3)) = N3.frac (28830522243492442614205634063883129072302471921580417782140928667170113275232) (140570580824226733217918822611686432519358542807794198395447933677116774701785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140570580824226733217918822611686432519358542807794198395447933677116774701785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140570580824226733217918822611686432519358542807794198395447933677116774701785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28830522243492442614205634063883129072302471921580417782140928667170113275232 : Int) * 140570580824226733217918822611686432519358542807794198395447933677116774701785 = (28830522243492442614205634063883129072302471921580417782140928667170113275232 : Int) * 140570580824226733217918822611686432519358542807794198395447933677116774701785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082P04LogY ^ 2) * q11EdgeS000G005082P04LogH3)) = q11EdgeS000G005082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P04LogY ^ 2) 2 3 q11EdgeS000G005082P04LogH3 q11EdgeS000G005082P04LogH2 q11EdgeS000G005082P04LogH3_exact hBridge32
theorem q11EdgeS000G005082P04LogH1_exact : hsum (q11EdgeS000G005082P04LogY ^ 2) 1 5 = q11EdgeS000G005082P04LogH1 := by
  have hBridge1 : q11EdgeS000G005082P04LogY = N3.frac (-345355622695) (1853667632857) := rfl
  have hInt2 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345355622695 : Int) * (-345355622695 : Int) * (3436083693101673745982449 : Int) = (119270506127051199063025 : Int) * 1853667632857 * 1853667632857 := rfl
  have hBridge6 : (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) = N3.frac (119270506127051199063025) (3436083693101673745982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P04LogY ^ 2) = (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) := pow_two q11EdgeS000G005082P04LogY
  have hBridge8 : (q11EdgeS000G005082P04LogY ^ 2) = N3.frac (119270506127051199063025) (3436083693101673745982449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P04LogH1 = N3.frac (32888544895974797909822907910386485688639397160375393300918496647928514093883013404471983620055830791) (96602456099991262974416005405867571926648953095613154078765588540319852319686377354281287464763794293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P04LogH2 = N3.frac (28830522243492442614205634063883129072302471921580417782140928667170113275232) (140570580824226733217918822611686432519358542807794198395447933677116774701785) := rfl
  have hInt19 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140570580824226733217918822611686432519358542807794198395447933677116774701785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (96602456099991262974416005405867571926648953095613154078765588540319852319686377354281287464763794293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119270506127051199063025 : Int) * (28830522243492442614205634063883129072302471921580417782140928667170113275232 : Int) * (96602456099991262974416005405867571926648953095613154078765588540319852319686377354281287464763794293 : Int) = (687726195977710251684239441763961713089746128504341941329967134488563320654220953044887798467899360 : Int) * 3436083693101673745982449 * 140570580824226733217918822611686432519358542807794198395447933677116774701785 := rfl
  have hBridge23 : ((q11EdgeS000G005082P04LogY ^ 2) * q11EdgeS000G005082P04LogH2) = N3.frac (687726195977710251684239441763961713089746128504341941329967134488563320654220953044887798467899360) (96602456099991262974416005405867571926648953095613154078765588540319852319686377354281287464763794293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96602456099991262974416005405867571926648953095613154078765588540319852319686377354281287464763794293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96602456099991262974416005405867571926648953095613154078765588540319852319686377354281287464763794293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 96602456099991262974416005405867571926648953095613154078765588540319852319686377354281287464763794293 + (687726195977710251684239441763961713089746128504341941329967134488563320654220953044887798467899360 : Int) * 3) * (96602456099991262974416005405867571926648953095613154078765588540319852319686377354281287464763794293 : Int) = (32888544895974797909822907910386485688639397160375393300918496647928514093883013404471983620055830791 : Int) * 3 * 96602456099991262974416005405867571926648953095613154078765588540319852319686377354281287464763794293 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082P04LogY ^ 2) * q11EdgeS000G005082P04LogH2)) = N3.frac (32888544895974797909822907910386485688639397160375393300918496647928514093883013404471983620055830791) (96602456099991262974416005405867571926648953095613154078765588540319852319686377354281287464763794293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96602456099991262974416005405867571926648953095613154078765588540319852319686377354281287464763794293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96602456099991262974416005405867571926648953095613154078765588540319852319686377354281287464763794293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32888544895974797909822907910386485688639397160375393300918496647928514093883013404471983620055830791 : Int) * 96602456099991262974416005405867571926648953095613154078765588540319852319686377354281287464763794293 = (32888544895974797909822907910386485688639397160375393300918496647928514093883013404471983620055830791 : Int) * 96602456099991262974416005405867571926648953095613154078765588540319852319686377354281287464763794293 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082P04LogY ^ 2) * q11EdgeS000G005082P04LogH2)) = q11EdgeS000G005082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P04LogY ^ 2) 1 4 q11EdgeS000G005082P04LogH2 q11EdgeS000G005082P04LogH1 q11EdgeS000G005082P04LogH2_exact hBridge32
theorem q11EdgeS000G005082P04LogH0_exact : hsum (q11EdgeS000G005082P04LogY ^ 2) 0 6 = q11EdgeS000G005082P04LogH0 := by
  have hBridge1 : q11EdgeS000G005082P04LogY = N3.frac (-345355622695) (1853667632857) := rfl
  have hInt2 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345355622695 : Int) * (-345355622695 : Int) * (3436083693101673745982449 : Int) = (119270506127051199063025 : Int) * 1853667632857 * 1853667632857 := rfl
  have hBridge6 : (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) = N3.frac (119270506127051199063025) (3436083693101673745982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P04LogY ^ 2) = (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) := pow_two q11EdgeS000G005082P04LogY
  have hBridge8 : (q11EdgeS000G005082P04LogY ^ 2) = N3.frac (119270506127051199063025) (3436083693101673745982449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P04LogH0 = N3.frac (335856757514275450306080754427328145959763446656229703757006492494191547226387906027036651564162702779630401906240349368966332) (331934124118750289731656704940170441190169890974186683099667546119222887535395160680328565395436717692284151143648662224363557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P04LogH1 = N3.frac (32888544895974797909822907910386485688639397160375393300918496647928514093883013404471983620055830791) (96602456099991262974416005405867571926648953095613154078765588540319852319686377354281287464763794293) := rfl
  have hInt19 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96602456099991262974416005405867571926648953095613154078765588540319852319686377354281287464763794293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (331934124118750289731656704940170441190169890974186683099667546119222887535395160680328565395436717692284151143648662224363557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119270506127051199063025 : Int) * (32888544895974797909822907910386485688639397160375393300918496647928514093883013404471983620055830791 : Int) * (331934124118750289731656704940170441190169890974186683099667546119222887535395160680328565395436717692284151143648662224363557 : Int) = (3922633395525160574424049487157704769593555682043020657338946374968659690992745346708086168725985087346250762591687144602775 : Int) * 3436083693101673745982449 * 96602456099991262974416005405867571926648953095613154078765588540319852319686377354281287464763794293 := rfl
  have hBridge23 : ((q11EdgeS000G005082P04LogY ^ 2) * q11EdgeS000G005082P04LogH1) = N3.frac (3922633395525160574424049487157704769593555682043020657338946374968659690992745346708086168725985087346250762591687144602775) (331934124118750289731656704940170441190169890974186683099667546119222887535395160680328565395436717692284151143648662224363557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (331934124118750289731656704940170441190169890974186683099667546119222887535395160680328565395436717692284151143648662224363557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (331934124118750289731656704940170441190169890974186683099667546119222887535395160680328565395436717692284151143648662224363557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 331934124118750289731656704940170441190169890974186683099667546119222887535395160680328565395436717692284151143648662224363557 + (3922633395525160574424049487157704769593555682043020657338946374968659690992745346708086168725985087346250762591687144602775 : Int) * 1) * (331934124118750289731656704940170441190169890974186683099667546119222887535395160680328565395436717692284151143648662224363557 : Int) = (335856757514275450306080754427328145959763446656229703757006492494191547226387906027036651564162702779630401906240349368966332 : Int) * 1 * 331934124118750289731656704940170441190169890974186683099667546119222887535395160680328565395436717692284151143648662224363557 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082P04LogY ^ 2) * q11EdgeS000G005082P04LogH1)) = N3.frac (335856757514275450306080754427328145959763446656229703757006492494191547226387906027036651564162702779630401906240349368966332) (331934124118750289731656704940170441190169890974186683099667546119222887535395160680328565395436717692284151143648662224363557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (331934124118750289731656704940170441190169890974186683099667546119222887535395160680328565395436717692284151143648662224363557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (331934124118750289731656704940170441190169890974186683099667546119222887535395160680328565395436717692284151143648662224363557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (335856757514275450306080754427328145959763446656229703757006492494191547226387906027036651564162702779630401906240349368966332 : Int) * 331934124118750289731656704940170441190169890974186683099667546119222887535395160680328565395436717692284151143648662224363557 = (335856757514275450306080754427328145959763446656229703757006492494191547226387906027036651564162702779630401906240349368966332 : Int) * 331934124118750289731656704940170441190169890974186683099667546119222887535395160680328565395436717692284151143648662224363557 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082P04LogY ^ 2) * q11EdgeS000G005082P04LogH1)) = q11EdgeS000G005082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P04LogY ^ 2) 0 5 q11EdgeS000G005082P04LogH1 q11EdgeS000G005082P04LogH0 q11EdgeS000G005082P04LogH1_exact hBridge32
theorem q11EdgeS000G005082P04LogP0_exact : (q11EdgeS000G005082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G005082P04LogP0 := by
  have hBridge1 : q11EdgeS000G005082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G005082P04LogP1_exact : (q11EdgeS000G005082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G005082P04LogP1 := by
  have hBridge1 : q11EdgeS000G005082P04LogP1 = N3.frac (119270506127051199063025) (3436083693101673745982449) := rfl
  have hBridge2 : q11EdgeS000G005082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082P04LogY = N3.frac (-345355622695) (1853667632857) := rfl
  have hInt4 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345355622695 : Int) * (-345355622695 : Int) * (3436083693101673745982449 : Int) = (119270506127051199063025 : Int) * 1853667632857 * 1853667632857 := rfl
  have hBridge8 : (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) = N3.frac (119270506127051199063025) (3436083693101673745982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P04LogY ^ 2) = (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) := pow_two q11EdgeS000G005082P04LogY
  have hBridge10 : (q11EdgeS000G005082P04LogY ^ 2) = N3.frac (119270506127051199063025) (3436083693101673745982449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119270506127051199063025 : Int) * (3436083693101673745982449 : Int) = (119270506127051199063025 : Int) * 1 * 3436083693101673745982449 := rfl
  have hBridge15 : (q11EdgeS000G005082P04LogP0 * (q11EdgeS000G005082P04LogY ^ 2)) = N3.frac (119270506127051199063025) (3436083693101673745982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119270506127051199063025 : Int) * 3436083693101673745982449 = (119270506127051199063025 : Int) * 3436083693101673745982449 := rfl
  have hBridge19 : (q11EdgeS000G005082P04LogP0 * (q11EdgeS000G005082P04LogY ^ 2)) = q11EdgeS000G005082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P04LogY ^ 2) 0 q11EdgeS000G005082P04LogP0 q11EdgeS000G005082P04LogP1 q11EdgeS000G005082P04LogP0_exact hBridge19
theorem q11EdgeS000G005082P04LogP2_exact : (q11EdgeS000G005082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G005082P04LogP2 := by
  have hBridge1 : q11EdgeS000G005082P04LogP2 = N3.frac (14225453631802957616449442464652404637922150625) (11806671145999237250163372096830417564168216037601) := rfl
  have hBridge2 : q11EdgeS000G005082P04LogP1 = N3.frac (119270506127051199063025) (3436083693101673745982449) := rfl
  have hBridge3 : q11EdgeS000G005082P04LogY = N3.frac (-345355622695) (1853667632857) := rfl
  have hInt4 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345355622695 : Int) * (-345355622695 : Int) * (3436083693101673745982449 : Int) = (119270506127051199063025 : Int) * 1853667632857 * 1853667632857 := rfl
  have hBridge8 : (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) = N3.frac (119270506127051199063025) (3436083693101673745982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P04LogY ^ 2) = (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) := pow_two q11EdgeS000G005082P04LogY
  have hBridge10 : (q11EdgeS000G005082P04LogY ^ 2) = N3.frac (119270506127051199063025) (3436083693101673745982449) := hBridge9.trans hBridge8
  have hInt11 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11806671145999237250163372096830417564168216037601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119270506127051199063025 : Int) * (119270506127051199063025 : Int) * (11806671145999237250163372096830417564168216037601 : Int) = (14225453631802957616449442464652404637922150625 : Int) * 3436083693101673745982449 * 3436083693101673745982449 := rfl
  have hBridge15 : (q11EdgeS000G005082P04LogP1 * (q11EdgeS000G005082P04LogY ^ 2)) = N3.frac (14225453631802957616449442464652404637922150625) (11806671145999237250163372096830417564168216037601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11806671145999237250163372096830417564168216037601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11806671145999237250163372096830417564168216037601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14225453631802957616449442464652404637922150625 : Int) * 11806671145999237250163372096830417564168216037601 = (14225453631802957616449442464652404637922150625 : Int) * 11806671145999237250163372096830417564168216037601 := rfl
  have hBridge19 : (q11EdgeS000G005082P04LogP1 * (q11EdgeS000G005082P04LogY ^ 2)) = q11EdgeS000G005082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P04LogY ^ 2) 1 q11EdgeS000G005082P04LogP1 q11EdgeS000G005082P04LogP2 q11EdgeS000G005082P04LogP1_exact hBridge19
theorem q11EdgeS000G005082P04LogP3_exact : (q11EdgeS000G005082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G005082P04LogP3 := by
  have hBridge1 : q11EdgeS000G005082P04LogP3 = N3.frac (1696677054552037388346508438237444607074050932467854157869892918140625) (40568710194582029788721160926893631318718194172523578180504454163670064849) := rfl
  have hBridge2 : q11EdgeS000G005082P04LogP2 = N3.frac (14225453631802957616449442464652404637922150625) (11806671145999237250163372096830417564168216037601) := rfl
  have hBridge3 : q11EdgeS000G005082P04LogY = N3.frac (-345355622695) (1853667632857) := rfl
  have hInt4 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345355622695 : Int) * (-345355622695 : Int) * (3436083693101673745982449 : Int) = (119270506127051199063025 : Int) * 1853667632857 * 1853667632857 := rfl
  have hBridge8 : (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) = N3.frac (119270506127051199063025) (3436083693101673745982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P04LogY ^ 2) = (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) := pow_two q11EdgeS000G005082P04LogY
  have hBridge10 : (q11EdgeS000G005082P04LogY ^ 2) = N3.frac (119270506127051199063025) (3436083693101673745982449) := hBridge9.trans hBridge8
  have hInt11 : (11806671145999237250163372096830417564168216037601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40568710194582029788721160926893631318718194172523578180504454163670064849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14225453631802957616449442464652404637922150625 : Int) * (119270506127051199063025 : Int) * (40568710194582029788721160926893631318718194172523578180504454163670064849 : Int) = (1696677054552037388346508438237444607074050932467854157869892918140625 : Int) * 11806671145999237250163372096830417564168216037601 * 3436083693101673745982449 := rfl
  have hBridge15 : (q11EdgeS000G005082P04LogP2 * (q11EdgeS000G005082P04LogY ^ 2)) = N3.frac (1696677054552037388346508438237444607074050932467854157869892918140625) (40568710194582029788721160926893631318718194172523578180504454163670064849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40568710194582029788721160926893631318718194172523578180504454163670064849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40568710194582029788721160926893631318718194172523578180504454163670064849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1696677054552037388346508438237444607074050932467854157869892918140625 : Int) * 40568710194582029788721160926893631318718194172523578180504454163670064849 = (1696677054552037388346508438237444607074050932467854157869892918140625 : Int) * 40568710194582029788721160926893631318718194172523578180504454163670064849 := rfl
  have hBridge19 : (q11EdgeS000G005082P04LogP2 * (q11EdgeS000G005082P04LogY ^ 2)) = q11EdgeS000G005082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P04LogY ^ 2) 2 q11EdgeS000G005082P04LogP2 q11EdgeS000G005082P04LogP3 q11EdgeS000G005082P04LogP2_exact hBridge19
theorem q11EdgeS000G005082P04LogP4_exact : (q11EdgeS000G005082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G005082P04LogP4 := by
  have hBridge1 : q11EdgeS000G005082P04LogP4 = N3.frac (202363531030575956842564394207244447374916712529969793261296970245740612457375258025187890625) (139397483549770942243024538825205731495885935202904984240642984906666453563761006283234181045835201) := rfl
  have hBridge2 : q11EdgeS000G005082P04LogP3 = N3.frac (1696677054552037388346508438237444607074050932467854157869892918140625) (40568710194582029788721160926893631318718194172523578180504454163670064849) := rfl
  have hBridge3 : q11EdgeS000G005082P04LogY = N3.frac (-345355622695) (1853667632857) := rfl
  have hInt4 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345355622695 : Int) * (-345355622695 : Int) * (3436083693101673745982449 : Int) = (119270506127051199063025 : Int) * 1853667632857 * 1853667632857 := rfl
  have hBridge8 : (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) = N3.frac (119270506127051199063025) (3436083693101673745982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P04LogY ^ 2) = (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) := pow_two q11EdgeS000G005082P04LogY
  have hBridge10 : (q11EdgeS000G005082P04LogY ^ 2) = N3.frac (119270506127051199063025) (3436083693101673745982449) := hBridge9.trans hBridge8
  have hInt11 : (40568710194582029788721160926893631318718194172523578180504454163670064849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139397483549770942243024538825205731495885935202904984240642984906666453563761006283234181045835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1696677054552037388346508438237444607074050932467854157869892918140625 : Int) * (119270506127051199063025 : Int) * (139397483549770942243024538825205731495885935202904984240642984906666453563761006283234181045835201 : Int) = (202363531030575956842564394207244447374916712529969793261296970245740612457375258025187890625 : Int) * 40568710194582029788721160926893631318718194172523578180504454163670064849 * 3436083693101673745982449 := rfl
  have hBridge15 : (q11EdgeS000G005082P04LogP3 * (q11EdgeS000G005082P04LogY ^ 2)) = N3.frac (202363531030575956842564394207244447374916712529969793261296970245740612457375258025187890625) (139397483549770942243024538825205731495885935202904984240642984906666453563761006283234181045835201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139397483549770942243024538825205731495885935202904984240642984906666453563761006283234181045835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139397483549770942243024538825205731495885935202904984240642984906666453563761006283234181045835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202363531030575956842564394207244447374916712529969793261296970245740612457375258025187890625 : Int) * 139397483549770942243024538825205731495885935202904984240642984906666453563761006283234181045835201 = (202363531030575956842564394207244447374916712529969793261296970245740612457375258025187890625 : Int) * 139397483549770942243024538825205731495885935202904984240642984906666453563761006283234181045835201 := rfl
  have hBridge19 : (q11EdgeS000G005082P04LogP3 * (q11EdgeS000G005082P04LogY ^ 2)) = q11EdgeS000G005082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P04LogY ^ 2) 3 q11EdgeS000G005082P04LogP3 q11EdgeS000G005082P04LogP4 q11EdgeS000G005082P04LogP3_exact hBridge19
theorem q11EdgeS000G005082P04LogP5_exact : (q11EdgeS000G005082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G005082P04LogP5 := by
  have hBridge1 : q11EdgeS000G005082P04LogP5 = N3.frac (24136000767674025108109160155303624302838370481293189554865391332307673777622961461986385485076975591224576181640625) (478981420084776752859533484762150708788123940799692183405003674053712680426255643117357237222852406482372512472797492387249) := rfl
  have hBridge2 : q11EdgeS000G005082P04LogP4 = N3.frac (202363531030575956842564394207244447374916712529969793261296970245740612457375258025187890625) (139397483549770942243024538825205731495885935202904984240642984906666453563761006283234181045835201) := rfl
  have hBridge3 : q11EdgeS000G005082P04LogY = N3.frac (-345355622695) (1853667632857) := rfl
  have hInt4 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345355622695 : Int) * (-345355622695 : Int) * (3436083693101673745982449 : Int) = (119270506127051199063025 : Int) * 1853667632857 * 1853667632857 := rfl
  have hBridge8 : (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) = N3.frac (119270506127051199063025) (3436083693101673745982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P04LogY ^ 2) = (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) := pow_two q11EdgeS000G005082P04LogY
  have hBridge10 : (q11EdgeS000G005082P04LogY ^ 2) = N3.frac (119270506127051199063025) (3436083693101673745982449) := hBridge9.trans hBridge8
  have hInt11 : (139397483549770942243024538825205731495885935202904984240642984906666453563761006283234181045835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (478981420084776752859533484762150708788123940799692183405003674053712680426255643117357237222852406482372512472797492387249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202363531030575956842564394207244447374916712529969793261296970245740612457375258025187890625 : Int) * (119270506127051199063025 : Int) * (478981420084776752859533484762150708788123940799692183405003674053712680426255643117357237222852406482372512472797492387249 : Int) = (24136000767674025108109160155303624302838370481293189554865391332307673777622961461986385485076975591224576181640625 : Int) * 139397483549770942243024538825205731495885935202904984240642984906666453563761006283234181045835201 * 3436083693101673745982449 := rfl
  have hBridge15 : (q11EdgeS000G005082P04LogP4 * (q11EdgeS000G005082P04LogY ^ 2)) = N3.frac (24136000767674025108109160155303624302838370481293189554865391332307673777622961461986385485076975591224576181640625) (478981420084776752859533484762150708788123940799692183405003674053712680426255643117357237222852406482372512472797492387249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (478981420084776752859533484762150708788123940799692183405003674053712680426255643117357237222852406482372512472797492387249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (478981420084776752859533484762150708788123940799692183405003674053712680426255643117357237222852406482372512472797492387249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24136000767674025108109160155303624302838370481293189554865391332307673777622961461986385485076975591224576181640625 : Int) * 478981420084776752859533484762150708788123940799692183405003674053712680426255643117357237222852406482372512472797492387249 = (24136000767674025108109160155303624302838370481293189554865391332307673777622961461986385485076975591224576181640625 : Int) * 478981420084776752859533484762150708788123940799692183405003674053712680426255643117357237222852406482372512472797492387249 := rfl
  have hBridge19 : (q11EdgeS000G005082P04LogP4 * (q11EdgeS000G005082P04LogY ^ 2)) = q11EdgeS000G005082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P04LogY ^ 2) 4 q11EdgeS000G005082P04LogP4 q11EdgeS000G005082P04LogP5 q11EdgeS000G005082P04LogP4_exact hBridge19
theorem q11EdgeS000G005082P04LogP6_exact : (q11EdgeS000G005082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G005082P04LogP6 := by
  have hBridge1 : q11EdgeS000G005082P04LogP6 = N3.frac (2878713027443377255819961014482130707286361179028467247103605089155777923209310769856163725427036671411922662175617922687462107207275390625) (1645820246851983913282146413711727098494028574432702865100944915669779708493840058308100464812195375996192986160897783407486854214565019675865392801) := rfl
  have hBridge2 : q11EdgeS000G005082P04LogP5 = N3.frac (24136000767674025108109160155303624302838370481293189554865391332307673777622961461986385485076975591224576181640625) (478981420084776752859533484762150708788123940799692183405003674053712680426255643117357237222852406482372512472797492387249) := rfl
  have hBridge3 : q11EdgeS000G005082P04LogY = N3.frac (-345355622695) (1853667632857) := rfl
  have hInt4 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345355622695 : Int) * (-345355622695 : Int) * (3436083693101673745982449 : Int) = (119270506127051199063025 : Int) * 1853667632857 * 1853667632857 := rfl
  have hBridge8 : (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) = N3.frac (119270506127051199063025) (3436083693101673745982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P04LogY ^ 2) = (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) := pow_two q11EdgeS000G005082P04LogY
  have hBridge10 : (q11EdgeS000G005082P04LogY ^ 2) = N3.frac (119270506127051199063025) (3436083693101673745982449) := hBridge9.trans hBridge8
  have hInt11 : (478981420084776752859533484762150708788123940799692183405003674053712680426255643117357237222852406482372512472797492387249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1645820246851983913282146413711727098494028574432702865100944915669779708493840058308100464812195375996192986160897783407486854214565019675865392801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24136000767674025108109160155303624302838370481293189554865391332307673777622961461986385485076975591224576181640625 : Int) * (119270506127051199063025 : Int) * (1645820246851983913282146413711727098494028574432702865100944915669779708493840058308100464812195375996192986160897783407486854214565019675865392801 : Int) = (2878713027443377255819961014482130707286361179028467247103605089155777923209310769856163725427036671411922662175617922687462107207275390625 : Int) * 478981420084776752859533484762150708788123940799692183405003674053712680426255643117357237222852406482372512472797492387249 * 3436083693101673745982449 := rfl
  have hBridge15 : (q11EdgeS000G005082P04LogP5 * (q11EdgeS000G005082P04LogY ^ 2)) = N3.frac (2878713027443377255819961014482130707286361179028467247103605089155777923209310769856163725427036671411922662175617922687462107207275390625) (1645820246851983913282146413711727098494028574432702865100944915669779708493840058308100464812195375996192986160897783407486854214565019675865392801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1645820246851983913282146413711727098494028574432702865100944915669779708493840058308100464812195375996192986160897783407486854214565019675865392801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1645820246851983913282146413711727098494028574432702865100944915669779708493840058308100464812195375996192986160897783407486854214565019675865392801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2878713027443377255819961014482130707286361179028467247103605089155777923209310769856163725427036671411922662175617922687462107207275390625 : Int) * 1645820246851983913282146413711727098494028574432702865100944915669779708493840058308100464812195375996192986160897783407486854214565019675865392801 = (2878713027443377255819961014482130707286361179028467247103605089155777923209310769856163725427036671411922662175617922687462107207275390625 : Int) * 1645820246851983913282146413711727098494028574432702865100944915669779708493840058308100464812195375996192986160897783407486854214565019675865392801 := rfl
  have hBridge19 : (q11EdgeS000G005082P04LogP5 * (q11EdgeS000G005082P04LogY ^ 2)) = q11EdgeS000G005082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P04LogY ^ 2) 5 q11EdgeS000G005082P04LogP5 q11EdgeS000G005082P04LogP6 q11EdgeS000G005082P04LogP5_exact hBridge19
def q11EdgeS000G005082P04LogPositive : QI := ⟨((554853273457 : Rat) / 549755813888), ((554853274201 : Rat) / 549755813888)⟩
theorem q11EdgeS000G005082P04LogPositive_exact : logPos q11EdgeS000G005082P04LogArgument q11EdgeS000G005082P04LogK = q11EdgeS000G005082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G005082P04LogArgument q11EdgeS000G005082P04LogK q11EdgeS000G005082P04LogDown q11EdgeS000G005082P04LogUp q11EdgeS000G005082P04LogY q11EdgeS000G005082P04LogH0 q11EdgeS000G005082P04LogP6 q11EdgeS000G005082P04LogPositive
    q11EdgeS000G005082P04LogDown_exact q11EdgeS000G005082P04LogUp_exact q11EdgeS000G005082P04LogY_exact q11EdgeS000G005082P04LogH0_exact q11EdgeS000G005082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P04LogDown = N3.frac (754156005081) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G005082P04LogUp = N3.frac (377078002541) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G005082P04LogY = N3.frac (-345355622695) (1853667632857) := rfl
  have hBridge7 : q11EdgeS000G005082P04LogH0 = N3.frac (335856757514275450306080754427328145959763446656229703757006492494191547226387906027036651564162702779630401906240349368966332) (331934124118750289731656704940170441190169890974186683099667546119222887535395160680328565395436717692284151143648662224363557) := rfl
  have hBridge8 : q11EdgeS000G005082P04LogP6 = N3.frac (2878713027443377255819961014482130707286361179028467247103605089155777923209310769856163725427036671411922662175617922687462107207275390625) (1645820246851983913282146413711727098494028574432702865100944915669779708493840058308100464812195375996192986160897783407486854214565019675865392801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (754156005081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754156005080 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G005082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853667632857 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853667632856 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345355622695 : Int) * 1 < (0 : Int) * 1853667632857 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345355622694 rfl
  have hBridge16 : q11EdgeS000G005082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G005082P04LogY) = N3.frac (345355622695) (1853667632857) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345355622695) (1853667632857))
  have hInt18 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (331934124118750289731656704940170441190169890974186683099667546119222887535395160680328565395436717692284151143648662224363557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (615295542119665480735962997983398239531103551579794398552173147618485766642112278300397813501557904634398134183864825075510750937566592349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345355622695 : Int) * (335856757514275450306080754427328145959763446656229703757006492494191547226387906027036651564162702779630401906240349368966332 : Int) * (615295542119665480735962997983398239531103551579794398552173147618485766642112278300397813501557904634398134183864825075510750937566592349 : Int) = (-115990019627666218492208047290205289973033953534861624941956358184489365462974695421584386306529155964753464812282750862653717896350104740 : Int) * 1853667632857 * 331934124118750289731656704940170441190169890974186683099667546119222887535395160680328565395436717692284151143648662224363557 := rfl
  have hBridge22 : (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogH0) = N3.frac (-115990019627666218492208047290205289973033953534861624941956358184489365462974695421584386306529155964753464812282750862653717896350104740) (615295542119665480735962997983398239531103551579794398552173147618485766642112278300397813501557904634398134183864825075510750937566592349) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (615295542119665480735962997983398239531103551579794398552173147618485766642112278300397813501557904634398134183864825075510750937566592349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (615295542119665480735962997983398239531103551579794398552173147618485766642112278300397813501557904634398134183864825075510750937566592349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-115990019627666218492208047290205289973033953534861624941956358184489365462974695421584386306529155964753464812282750862653717896350104740 : Int) * (615295542119665480735962997983398239531103551579794398552173147618485766642112278300397813501557904634398134183864825075510750937566592349 : Int) = (-231980039255332436984416094580410579946067907069723249883912716368978730925949390843168772613058311929506929624565501725307435792700209480 : Int) * 1 * 615295542119665480735962997983398239531103551579794398552173147618485766642112278300397813501557904634398134183864825075510750937566592349 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogH0)) = N3.frac (-231980039255332436984416094580410579946067907069723249883912716368978730925949390843168772613058311929506929624565501725307435792700209480) (615295542119665480735962997983398239531103551579794398552173147618485766642112278300397813501557904634398134183864825075510750937566592349) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1645820246851983913282146413711727098494028574432702865100944915669779708493840058308100464812195375996192986160897783407486854214565019675865392801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3050803721090240426587959904265108977846606837118386551600110358183550038934427997649939444996563625688264130900617554302894448503258193994477032086396158862457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345355622695 : Int) * (2878713027443377255819961014482130707286361179028467247103605089155777923209310769856163725427036671411922662175617922687462107207275390625 : Int) * (3050803721090240426587959904265108977846606837118386551600110358183550038934427997649939444996563625688264130900617554302894448503258193994477032086396158862457 : Int) = (994179730152916176037502948967100163365262038664050681254877970744764676527085413745445258978725254444064655842842651136130843903785439963646240234375 : Int) * 1853667632857 * 1645820246851983913282146413711727098494028574432702865100944915669779708493840058308100464812195375996192986160897783407486854214565019675865392801 := rfl
  have hBridge32 : ((-q11EdgeS000G005082P04LogY) * q11EdgeS000G005082P04LogP6) = N3.frac (994179730152916176037502948967100163365262038664050681254877970744764676527085413745445258978725254444064655842842651136130843903785439963646240234375) (3050803721090240426587959904265108977846606837118386551600110358183550038934427997649939444996563625688264130900617554302894448503258193994477032086396158862457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853667632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345355622695 : Int) * (-345355622695 : Int) * (3436083693101673745982449 : Int) = (119270506127051199063025 : Int) * 1853667632857 * 1853667632857 := rfl
  have hBridge37 : (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) = N3.frac (119270506127051199063025) (3436083693101673745982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G005082P04LogY ^ 2) = (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogY) := pow_two q11EdgeS000G005082P04LogY
  have hBridge39 : (q11EdgeS000G005082P04LogY ^ 2) = N3.frac (119270506127051199063025) (3436083693101673745982449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3436083693101673745982449 - (119270506127051199063025 : Int) * 1) * (3436083693101673745982449 : Int) = (3316813186974622546919424 : Int) * 1 * 3436083693101673745982449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G005082P04LogY ^ 2)) = N3.frac (3316813186974622546919424) (3436083693101673745982449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3050803721090240426587959904265108977846606837118386551600110358183550038934427997649939444996563625688264130900617554302894448503258193994477032086396158862457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3436083693101673745982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2944906735915159833741568762107440426814581844751663960894334914368364617909195708780284464461309954986563838235063324500061100221193938694977416830804801093632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3316813186974622546919424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (994179730152916176037502948967100163365262038664050681254877970744764676527085413745445258978725254444064655842842651136130843903785439963646240234375 : Int) * 3436083693101673745982449 * (2944906735915159833741568762107440426814581844751663960894334914368364617909195708780284464461309954986563838235063324500061100221193938694977416830804801093632 : Int) = (994179730152916176037502948967100163365262038664050681254877970744764676527085413745445258978725254444064655842842651136130843903785439963646240234375 : Int) * 3050803721090240426587959904265108977846606837118386551600110358183550038934427997649939444996563625688264130900617554302894448503258193994477032086396158862457 * (3316813186974622546919424 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G005082P04LogY) * q11EdgeS000G005082P04LogP6) / ((1 : Rat) - (q11EdgeS000G005082P04LogY ^ 2))) = N3.frac (994179730152916176037502948967100163365262038664050681254877970744764676527085413745445258978725254444064655842842651136130843903785439963646240234375) (2944906735915159833741568762107440426814581844751663960894334914368364617909195708780284464461309954986563838235063324500061100221193938694977416830804801093632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2944906735915159833741568762107440426814581844751663960894334914368364617909195708780284464461309954986563838235063324500061100221193938694977416830804801093632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1472453367957579916870784381053720213407290922375831980447167457184182308954597854390142232230654977493281919117531662250030550110596969347488708415402400546816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (994179730152916176037502948967100163365262038664050681254877970744764676527085413745445258978725254444064655842842651136130843903785439963646240234375 : Int) * (1472453367957579916870784381053720213407290922375831980447167457184182308954597854390142232230654977493281919117531662250030550110596969347488708415402400546816 : Int) = (994179730152916176037502948967100163365262038664050681254877970744764676527085413745445258978725254444064655842842651136130843903785439963646240234375 : Int) * 1 * 2944906735915159833741568762107440426814581844751663960894334914368364617909195708780284464461309954986563838235063324500061100221193938694977416830804801093632 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G005082P04LogY) * q11EdgeS000G005082P04LogP6) / ((1 : Rat) - (q11EdgeS000G005082P04LogY ^ 2)))) = N3.frac (994179730152916176037502948967100163365262038664050681254877970744764676527085413745445258978725254444064655842842651136130843903785439963646240234375) (1472453367957579916870784381053720213407290922375831980447167457184182308954597854390142232230654977493281919117531662250030550110596969347488708415402400546816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G005082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G005082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G005082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G005082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((377078002541 : Int) * 1099511627776 - (754156005081 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G005082P04LogUp - q11EdgeS000G005082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754156005081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (754156005081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (754156005081 : Int) = (1 : Int) * 1099511627776 * (754156005081 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G005082P04LogUp - q11EdgeS000G005082P04LogDown) / q11EdgeS000G005082P04LogDown) = N3.frac (1) (754156005081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (615295542119665480735962997983398239531103551579794398552173147618485766642112278300397813501557904634398134183864825075510750937566592349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1472453367957579916870784381053720213407290922375831980447167457184182308954597854390142232230654977493281919117531662250030550110596969347488708415402400546816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (340136727998200960797151192023409369297084203068817187483295682609546113368512104364122855645281299800948123316149813979757057075547899919269891643957954526314496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-231980039255332436984416094580410579946067907069723249883912716368978730925949390843168772613058311929506929624565501725307435792700209480 : Int) * 1472453367957579916870784381053720213407290922375831980447167457184182308954597854390142232230654977493281919117531662250030550110596969347488708415402400546816 - (994179730152916176037502948967100163365262038664050681254877970744764676527085413745445258978725254444064655842842651136130843903785439963646240234375 : Int) * 615295542119665480735962997983398239531103551579794398552173147618485766642112278300397813501557904634398134183864825075510750937566592349) * (340136727998200960797151192023409369297084203068817187483295682609546113368512104364122855645281299800948123316149813979757057075547899919269891643957954526314496 : Int) = (-128239075782485055081477876404223163848787062323401090917937920641982334818592543712259976658532157056271076621132206717366200019029467427029148882335370407630545 : Int) * 615295542119665480735962997983398239531103551579794398552173147618485766642112278300397813501557904634398134183864825075510750937566592349 * 1472453367957579916870784381053720213407290922375831980447167457184182308954597854390142232230654977493281919117531662250030550110596969347488708415402400546816 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P04LogY) * q11EdgeS000G005082P04LogP6) / ((1 : Rat) - (q11EdgeS000G005082P04LogY ^ 2))))) = N3.frac (-128239075782485055081477876404223163848787062323401090917937920641982334818592543712259976658532157056271076621132206717366200019029467427029148882335370407630545) (340136727998200960797151192023409369297084203068817187483295682609546113368512104364122855645281299800948123316149813979757057075547899919269891643957954526314496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G005082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (340136727998200960797151192023409369297084203068817187483295682609546113368512104364122855645281299800948123316149813979757057075547899919269891643957954526314496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (162189830779171448134017559062676129005949117216499894849441376976750427898651172811566760847702646160577832849574000348928955590986204108843751737574555648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-128239075782485055081477876404223163848787062323401090917937920641982334818592543712259976658532157056271076621132206717366200019029467427029148882335370407630545 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 340136727998200960797151192023409369297084203068817187483295682609546113368512104364122855645281299800948123316149813979757057075547899919269891643957954526314496) * (162189830779171448134017559062676129005949117216499894849441376976750427898651172811566760847702646160577832849574000348928955590986204108843751737574555648000000000000000000000 : Int) = (163693691373439291870246473880253436640870388046560352195625724959881270093680113342083676011930754827237012200700021819245396508715055054766251159522498905158954469010225421307 : Int) * 340136727998200960797151192023409369297084203068817187483295682609546113368512104364122855645281299800948123316149813979757057075547899919269891643957954526314496 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P04LogY) * q11EdgeS000G005082P04LogP6) / ((1 : Rat) - (q11EdgeS000G005082P04LogY ^ 2))))) + ((q11EdgeS000G005082P04LogK : Rat) * L2.lo)) = N3.frac (163693691373439291870246473880253436640870388046560352195625724959881270093680113342083676011930754827237012200700021819245396508715055054766251159522498905158954469010225421307) (162189830779171448134017559062676129005949117216499894849441376976750427898651172811566760847702646160577832849574000348928955590986204108843751737574555648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (615295542119665480735962997983398239531103551579794398552173147618485766642112278300397813501557904634398134183864825075510750937566592349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1472453367957579916870784381053720213407290922375831980447167457184182308954597854390142232230654977493281919117531662250030550110596969347488708415402400546816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (340136727998200960797151192023409369297084203068817187483295682609546113368512104364122855645281299800948123316149813979757057075547899919269891643957954526314496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-231980039255332436984416094580410579946067907069723249883912716368978730925949390843168772613058311929506929624565501725307435792700209480 : Int) * 1472453367957579916870784381053720213407290922375831980447167457184182308954597854390142232230654977493281919117531662250030550110596969347488708415402400546816 + (994179730152916176037502948967100163365262038664050681254877970744764676527085413745445258978725254444064655842842651136130843903785439963646240234375 : Int) * 615295542119665480735962997983398239531103551579794398552173147618485766642112278300397813501557904634398134183864825075510750937566592349) * (340136727998200960797151192023409369297084203068817187483295682609546113368512104364122855645281299800948123316149813979757057075547899919269891643957954526314496 : Int) = (-128239075323174019750830603074896801425986786848650029055146505902228712334511263156746515508136447408100009067974335717972895194137017543480275619130807419349295 : Int) * 615295542119665480735962997983398239531103551579794398552173147618485766642112278300397813501557904634398134183864825075510750937566592349 * 1472453367957579916870784381053720213407290922375831980447167457184182308954597854390142232230654977493281919117531662250030550110596969347488708415402400546816 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P04LogY) * q11EdgeS000G005082P04LogP6) / ((1 : Rat) - (q11EdgeS000G005082P04LogY ^ 2))))) = N3.frac (-128239075323174019750830603074896801425986786848650029055146505902228712334511263156746515508136447408100009067974335717972895194137017543480275619130807419349295) (340136727998200960797151192023409369297084203068817187483295682609546113368512104364122855645281299800948123316149813979757057075547899919269891643957954526314496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (340136727998200960797151192023409369297084203068817187483295682609546113368512104364122855645281299800948123316149813979757057075547899919269891643957954526314496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754156005081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (340136727998200960797151192023409369297084203068817187483295682609546113368512104364122855645281299800948123316149813979757057075547899919269891643957954526314496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-128239075323174019750830603074896801425986786848650029055146505902228712334511263156746515508136447408100009067974335717972895194137017543480275619130807419349295 : Int) * 754156005081 + (1 : Int) * 340136727998200960797151192023409369297084203068817187483295682609546113368512104364122855645281299800948123316149813979757057075547899919269891643957954526314496) * (340136727998200960797151192023409369297084203068817187483295682609546113368512104364122855645281299800948123316149813979757057075547899919269891643957954526314496 : Int) = (-128239075322723003348777729900160403928403032712802764777160429558559707804377797274673878072973096526345709599950011140187189538741334658228307644396109807692079 : Int) * 340136727998200960797151192023409369297084203068817187483295682609546113368512104364122855645281299800948123316149813979757057075547899919269891643957954526314496 * 754156005081 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P04LogY) * q11EdgeS000G005082P04LogP6) / ((1 : Rat) - (q11EdgeS000G005082P04LogY ^ 2))))) + ((q11EdgeS000G005082P04LogUp - q11EdgeS000G005082P04LogDown) / q11EdgeS000G005082P04LogDown)) = N3.frac (-128239075322723003348777729900160403928403032712802764777160429558559707804377797274673878072973096526345709599950011140187189538741334658228307644396109807692079) (340136727998200960797151192023409369297084203068817187483295682609546113368512104364122855645281299800948123316149813979757057075547899919269891643957954526314496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G005082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (340136727998200960797151192023409369297084203068817187483295682609546113368512104364122855645281299800948123316149813979757057075547899919269891643957954526314496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (162189830779171448134017559062676129005949117216499894849441376976750427898651172811566760847702646160577832849574000348928955590986204108843751737574555648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-128239075322723003348777729900160403928403032712802764777160429558559707804377797274673878072973096526345709599950011140187189538741334658228307644396109807692079 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 340136727998200960797151192023409369297084203068817187483295682609546113368512104364122855645281299800948123316149813979757057075547899919269891643957954526314496) * (162189830779171448134017559062676129005949117216499894849441376976750427898651172811566760847702646160577832849574000348928955590986204108843751737574555648000000000000000000000 : Int) = (163693691592670922068429733825197418689848398221619262984815854950249284138051402501288726867708535712291415855023961226966394665701497809874300243275300990929087384167503438853 : Int) * 340136727998200960797151192023409369297084203068817187483295682609546113368512104364122855645281299800948123316149813979757057075547899919269891643957954526314496 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P04LogY) * q11EdgeS000G005082P04LogP6) / ((1 : Rat) - (q11EdgeS000G005082P04LogY ^ 2))))) + ((q11EdgeS000G005082P04LogUp - q11EdgeS000G005082P04LogDown) / q11EdgeS000G005082P04LogDown)) + ((q11EdgeS000G005082P04LogK : Rat) * L2.hi)) = N3.frac (163693691592670922068429733825197418689848398221619262984815854950249284138051402501288726867708535712291415855023961226966394665701497809874300243275300990929087384167503438853) (162189830779171448134017559062676129005949117216499894849441376976750427898651172811566760847702646160577832849574000348928955590986204108843751737574555648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (162189830779171448134017559062676129005949117216499894849441376976750427898651172811566760847702646160577832849574000348928955590986204108843751737574555648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109706546914 : Int) * 162189830779171448134017559062676129005949117216499894849441376976750427898651172811566760847702646160577832849574000348928955590986204108843751737574555648000000000000000000000 ≤ (163693691373439291870246473880253436640870388046560352195625724959881270093680113342083676011930754827237012200700021819245396508715055054766251159522498905158954469010225421307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152063112989989713116349405293291661001620061818612070756069372212407292054567156991633315976530098912212274033840332110082847986099289727282560336484201971702700569954963423232 rfl
  have hInt115 : (163693691373439291870246473880253436640870388046560352195625724959881270093680113342083676011930754827237012200700021819245396508715055054766251159522498905158954469010225421307 : Int) * 1099511627776 < ((1109706546914 : Int)+1) * 162189830779171448134017559062676129005949117216499894849441376976750427898651172811566760847702646160577832849574000348928955590986204108843751737574555648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10126717789181735017668153769384468004329055397887824093372004764343135844084015819933444871172547248365558815733668238846107604886914381561191401090353676297299430045036576767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P04LogY) * q11EdgeS000G005082P04LogP6) / ((1 : Rat) - (q11EdgeS000G005082P04LogY ^ 2))))) + ((q11EdgeS000G005082P04LogK : Rat) * L2.lo))) = N3.frac (1109706546914) 1099511627776 := root129_rdn_cert (1109706546914 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (162189830779171448134017559062676129005949117216499894849441376976750427898651172811566760847702646160577832849574000348928955590986204108843751737574555648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109706548402 : Int)-1) * 162189830779171448134017559062676129005949117216499894849441376976750427898651172811566760847702646160577832849574000348928955590986204108843751737574555648000000000000000000000 < (163693691592670922068429733825197418689848398221619262984815854950249284138051402501288726867708535712291415855023961226966394665701497809874300243275300990929087384167503438853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23511323552599957851736922901023553963796479399277040099312130995626240717401066788949610901920570415652265705409839296385544622306966713372502689406761504157556695339712380927 rfl
  have hInt119 : (163693691592670922068429733825197418689848398221619262984815854950249284138051402501288726867708535712291415855023961226966394665701497809874300243275300990929087384167503438853 : Int) * 1099511627776 ≤ (1109706548402 : Int) * 162189830779171448134017559062676129005949117216499894849441376976750427898651172811566760847702646160577832849574000348928955590986204108843751737574555648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138678507226571490282280636161652575042152637817222854750129245981124187181250106022617149945782075744925567144164161052543410968679237395471249048167794143842443304660287619072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P04LogY) * q11EdgeS000G005082P04LogP6) / ((1 : Rat) - (q11EdgeS000G005082P04LogY ^ 2))))) + ((q11EdgeS000G005082P04LogUp - q11EdgeS000G005082P04LogDown) / q11EdgeS000G005082P04LogDown)) + ((q11EdgeS000G005082P04LogK : Rat) * L2.hi))) = N3.frac (1109706548402) 1099511627776 := root129_rup_cert (1109706548402 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G005082P04LogPositive.lo = N3.frac (554853273457) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G005082P04LogPositive.hi = N3.frac (554853274201) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109706546914 : Int) * 549755813888 = (554853273457 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P04LogY) * q11EdgeS000G005082P04LogP6) / ((1 : Rat) - (q11EdgeS000G005082P04LogY ^ 2))))) + ((q11EdgeS000G005082P04LogK : Rat) * L2.lo))) = q11EdgeS000G005082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109706548402 : Int) * 549755813888 = (554853274201 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G005082P04LogY * q11EdgeS000G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P04LogY) * q11EdgeS000G005082P04LogP6) / ((1 : Rat) - (q11EdgeS000G005082P04LogY ^ 2))))) + ((q11EdgeS000G005082P04LogUp - q11EdgeS000G005082P04LogDown) / q11EdgeS000G005082P04LogDown)) + ((q11EdgeS000G005082P04LogK : Rat) * L2.hi))) = q11EdgeS000G005082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G005082P04LogValue : QI := ⟨((554853273457 : Rat) / 549755813888), ((554853274201 : Rat) / 549755813888)⟩
theorem q11EdgeS000G005082P04LogValue_exact : logI q11EdgeS000G005082P04LogArgument = q11EdgeS000G005082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G005082P04LogArgument q11EdgeS000G005082P04LogK q11EdgeS000G005082P04LogPositive q11EdgeS000G005082P04LogValue q11EdgeS000G005082P04LogK_exact q11EdgeS000G005082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P04LogArgument = N3.frac (16746223219128621277514546400597201052361) (6103732857230893568861166513834025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6103732857230893568861166513834025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103732857230893568861166513834024999999 rfl
  have hInt7 : (0 : Int) * 6103732857230893568861166513834025000000 < (16746223219128621277514546400597201052361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16746223219128621277514546400597201052360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G005082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082P04LogPositive.lo = N3.frac (554853273457) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G005082P04LogPositive.hi = N3.frac (554853274201) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G005082P04LogValue.lo = N3.frac (554853273457) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G005082P04LogValue.hi = N3.frac (554853274201) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (554853273457 : Int) * 549755813888 = (554853273457 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G005082P04LogPositive.lo = q11EdgeS000G005082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (554853274201 : Int) * 549755813888 = (554853274201 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G005082P04LogPositive.hi = q11EdgeS000G005082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G005082P04AtanMagnitude : Rat := ((129404998475428554019 : Rat) / 754711006250000000)
def q11EdgeS000G005082P04AtanReduced : Rat := ((754711006250000000 : Rat) / 129404998475428554019)
def q11EdgeS000G005082P04AtanRatio : Rat := ((754711006250000000 : Rat) / 129404998475428554019)
def q11EdgeS000G005082P04AtanDown : Rat := ((6412530711 : Rat) / 1099511627776)
def q11EdgeS000G005082P04AtanUp : Rat := ((801566339 : Rat) / 137438953472)
def q11EdgeS000G005082P04AtanIndex : Nat := 0
theorem q11EdgeS000G005082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G005082P04AtanArgument = q11EdgeS000G005082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G005082P04AtanArgument = N3.frac (129404998475428554019) (754711006250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (0 : Int) * 754711006250000000 ≤ (129404998475428554019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129404998475428554019 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G005082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G005082P04AtanMagnitude = N3.frac (129404998475428554019) (754711006250000000) := rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129404998475428554019 : Int) * 754711006250000000 = (129404998475428554019 : Int) * 754711006250000000 := rfl
  have hBridge11 : q11EdgeS000G005082P04AtanArgument = q11EdgeS000G005082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G005082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G005082P04AtanMagnitude = q11EdgeS000G005082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G005082P04AtanMagnitude = N3.frac (129404998475428554019) (754711006250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (1 : Int) * 754711006250000000 < (129404998475428554019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128650287469178554018 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G005082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129404998475428554019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129404998475428554019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 754711006250000000 * (129404998475428554019 : Int) = (754711006250000000 : Int) * 1 * (129404998475428554019 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G005082P04AtanMagnitude) = N3.frac (754711006250000000) (129404998475428554019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G005082P04AtanReduced = N3.frac (754711006250000000) (129404998475428554019) := rfl
  have hInt14 : (129404998475428554019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (129404998475428554019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (754711006250000000 : Int) * 129404998475428554019 = (754711006250000000 : Int) * 129404998475428554019 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G005082P04AtanMagnitude) = q11EdgeS000G005082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G005082P04AtanIndex_exact : atIdx q11EdgeS000G005082P04AtanReduced = q11EdgeS000G005082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G005082P04AtanReduced = N3.frac (754711006250000000) (129404998475428554019) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (129404998475428554019 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129404998475428554018 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (754711006250000000 : Int) * 8 < (1 : Int) * 129404998475428554019 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123367310425428554018 rfl
  have hBridge13 : q11EdgeS000G005082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G005082P04AtanIndex]
theorem q11EdgeS000G005082P04AtanRatio_exact : (q11EdgeS000G005082P04AtanReduced - (q11EdgeS000G005082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G005082P04AtanReduced * ((q11EdgeS000G005082P04AtanIndex : Rat) / 4)) = q11EdgeS000G005082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G005082P04AtanReduced = N3.frac (754711006250000000) (129404998475428554019) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G005082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G005082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G005082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G005082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (129404998475428554019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129404998475428554019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((754711006250000000 : Int) * 1 - (0 : Int) * 129404998475428554019) * (129404998475428554019 : Int) = (754711006250000000 : Int) * 129404998475428554019 * 1 := rfl
  have hBridge16 : (q11EdgeS000G005082P04AtanReduced - ((q11EdgeS000G005082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (754711006250000000) (129404998475428554019) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (129404998475428554019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (754711006250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 129404998475428554019 * 1 := rfl
  have hBridge22 : (q11EdgeS000G005082P04AtanReduced * ((q11EdgeS000G005082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G005082P04AtanReduced * ((q11EdgeS000G005082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (129404998475428554019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129404998475428554019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (754711006250000000 : Int) * 1 * (129404998475428554019 : Int) = (754711006250000000 : Int) * 129404998475428554019 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082P04AtanReduced - ((q11EdgeS000G005082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082P04AtanReduced * ((q11EdgeS000G005082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (754711006250000000) (129404998475428554019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G005082P04AtanRatio = N3.frac (754711006250000000) (129404998475428554019) := rfl
  have hInt35 : (129404998475428554019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (129404998475428554019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (754711006250000000 : Int) * 129404998475428554019 = (754711006250000000 : Int) * 129404998475428554019 := rfl
  have hBridge38 : ((q11EdgeS000G005082P04AtanReduced - ((q11EdgeS000G005082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082P04AtanReduced * ((q11EdgeS000G005082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G005082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G005082P04AtanDown_exact : rdn q11EdgeS000G005082P04AtanRatio = q11EdgeS000G005082P04AtanDown := by
  have hBridge1 : q11EdgeS000G005082P04AtanRatio = N3.frac (754711006250000000) (129404998475428554019) := rfl
  have hInt2 : 0 < (129404998475428554019 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6412530711 : Int) * 129404998475428554019 ≤ (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101806628066840022491 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 < ((6412530711 : Int)+1) * 129404998475428554019 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27598370408588531527 rfl
  have hBridge5 : (rdn q11EdgeS000G005082P04AtanRatio) = N3.frac (6412530711) 1099511627776 := root129_rdn_cert (6412530711 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082P04AtanDown = N3.frac (6412530711) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6412530711 : Int) * 1099511627776 = (6412530711 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G005082P04AtanRatio) = q11EdgeS000G005082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G005082P04AtanUp_exact : rup q11EdgeS000G005082P04AtanRatio = q11EdgeS000G005082P04AtanUp := by
  have hBridge1 : q11EdgeS000G005082P04AtanRatio = N3.frac (754711006250000000) (129404998475428554019) := rfl
  have hInt2 : 0 < (129404998475428554019 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6412530712 : Int)-1) * 129404998475428554019 < (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101806628066840022490 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 ≤ (6412530712 : Int) * 129404998475428554019 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27598370408588531528 rfl
  have hBridge5 : (rup q11EdgeS000G005082P04AtanRatio) = N3.frac (6412530712) 1099511627776 := root129_rup_cert (6412530712 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082P04AtanUp = N3.frac (801566339) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6412530712 : Int) * 137438953472 = (801566339 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G005082P04AtanRatio) = q11EdgeS000G005082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G005082P04AtanH0 : Rat := ((994154931396710883016632750518339679194458386032256593313136408550805654635768043151014065592573819850630601862480375132397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G005082P04AtanH1 : Rat := ((822338226227218421249761343983190580940727487565593462473436839695573037689809660343327567307274409 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G005082P04AtanH2 : Rat := ((136043918699055286164017926582044210683154646852946077384237183206174144077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G005082P04AtanH3 : Rat := ((16076092711309981738933622383203800102254931522535 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G005082P04AtanH4 : Rat := ((13297813930809845258278247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G005082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082P04AtanP1 : Rat := ((41120550119518165521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G005082P04AtanP2 : Rat := ((1690899642131805416713704989505153201441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G005082P04AtanP3 : Rat := ((69530723481356234535955526799549100282355180762288493715761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G005082P04AtanP4 : Rat := ((2859141599761467627887101834370828033538861084007876450322707135224091524476481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G005082P04AtanP5 : Rat := ((117569475451790776634180787403031225235851765954324622393596258546726261989332061033783279029611601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G005082P04AtanP6 : Rat := ((4834521507840823247388939075070874263945702049383066978116117374387245431879368775461337021368879635403797588659809121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G005082P04AtanH6_exact : hsum (-q11EdgeS000G005082P04AtanDown ^ 2) 6 0 = q11EdgeS000G005082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G005082P04AtanDown = N3.frac (6412530711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6412530711 : Int) * (6412530711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41120550119518165521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P04AtanDown ^ 2) = (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) := pow_two q11EdgeS000G005082P04AtanDown
  have hBridge8 : (q11EdgeS000G005082P04AtanDown ^ 2) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P04AtanDown ^ 2)) = N3.frac (-41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G005082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G005082P04AtanH5_exact : hsum (-q11EdgeS000G005082P04AtanDown ^ 2) 5 1 = q11EdgeS000G005082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G005082P04AtanDown = N3.frac (6412530711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6412530711 : Int) * (6412530711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41120550119518165521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P04AtanDown ^ 2) = (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) := pow_two q11EdgeS000G005082P04AtanDown
  have hBridge8 : (q11EdgeS000G005082P04AtanDown ^ 2) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P04AtanDown ^ 2)) = N3.frac (-41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-41120550119518165521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P04AtanDown ^ 2)) * q11EdgeS000G005082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082P04AtanDown ^ 2)) * q11EdgeS000G005082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082P04AtanDown ^ 2)) * q11EdgeS000G005082P04AtanH6)) = q11EdgeS000G005082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P04AtanDown ^ 2) 5 0 q11EdgeS000G005082P04AtanH6 q11EdgeS000G005082P04AtanH5 q11EdgeS000G005082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_39f83e348e78b8ee : q11EdgeS000G005082P04AtanH4 = N3.frac (13297813930809845258278247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G005082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P04AtanH4_exact : hsum (-q11EdgeS000G005082P04AtanDown ^ 2) 4 2 = q11EdgeS000G005082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G005082P04AtanDown = N3.frac (6412530711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6412530711 : Int) * (6412530711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41120550119518165521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P04AtanDown ^ 2) = (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) := pow_two q11EdgeS000G005082P04AtanDown
  have hBridge8 : (q11EdgeS000G005082P04AtanDown ^ 2) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P04AtanDown ^ 2)) = N3.frac (-41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P04AtanH4 = N3.frac (13297813930809845258278247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39f83e348e78b8ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-41120550119518165521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-41120550119518165521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P04AtanDown ^ 2)) * q11EdgeS000G005082P04AtanH5) = N3.frac (-41120550119518165521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-41120550119518165521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297813930809845258278247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082P04AtanDown ^ 2)) * q11EdgeS000G005082P04AtanH5)) = N3.frac (13297813930809845258278247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297813930809845258278247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297813930809845258278247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082P04AtanDown ^ 2)) * q11EdgeS000G005082P04AtanH5)) = q11EdgeS000G005082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P04AtanDown ^ 2) 4 1 q11EdgeS000G005082P04AtanH5 q11EdgeS000G005082P04AtanH4 q11EdgeS000G005082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_92d7d4574e1562bf : q11EdgeS000G005082P04AtanH3 = N3.frac (16076092711309981738933622383203800102254931522535) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G005082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P04AtanH3_exact : hsum (-q11EdgeS000G005082P04AtanDown ^ 2) 3 3 = q11EdgeS000G005082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G005082P04AtanDown = N3.frac (6412530711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6412530711 : Int) * (6412530711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41120550119518165521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P04AtanDown ^ 2) = (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) := pow_two q11EdgeS000G005082P04AtanDown
  have hBridge8 : (q11EdgeS000G005082P04AtanDown ^ 2) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P04AtanDown ^ 2)) = N3.frac (-41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P04AtanH3 = N3.frac (16076092711309981738933622383203800102254931522535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_92d7d4574e1562bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P04AtanH4 = N3.frac (13297813930809845258278247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39f83e348e78b8ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-41120550119518165521 : Int) * (13297813930809845258278247 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-60757047135765900987253810759016280046635743 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P04AtanDown ^ 2)) * q11EdgeS000G005082P04AtanH4) = N3.frac (-60757047135765900987253810759016280046635743) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-60757047135765900987253810759016280046635743 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076092711309981738933622383203800102254931522535 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082P04AtanDown ^ 2)) * q11EdgeS000G005082P04AtanH4)) = N3.frac (16076092711309981738933622383203800102254931522535) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076092711309981738933622383203800102254931522535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076092711309981738933622383203800102254931522535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082P04AtanDown ^ 2)) * q11EdgeS000G005082P04AtanH4)) = q11EdgeS000G005082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P04AtanDown ^ 2) 3 2 q11EdgeS000G005082P04AtanH4 q11EdgeS000G005082P04AtanH3 q11EdgeS000G005082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b76551810074c8c6 : q11EdgeS000G005082P04AtanH2 = N3.frac (136043918699055286164017926582044210683154646852946077384237183206174144077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G005082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P04AtanH2_exact : hsum (-q11EdgeS000G005082P04AtanDown ^ 2) 2 4 = q11EdgeS000G005082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G005082P04AtanDown = N3.frac (6412530711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6412530711 : Int) * (6412530711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41120550119518165521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P04AtanDown ^ 2) = (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) := pow_two q11EdgeS000G005082P04AtanDown
  have hBridge8 : (q11EdgeS000G005082P04AtanDown ^ 2) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P04AtanDown ^ 2)) = N3.frac (-41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P04AtanH2 = N3.frac (136043918699055286164017926582044210683154646852946077384237183206174144077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b76551810074c8c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P04AtanH3 = N3.frac (16076092711309981738933622383203800102254931522535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_92d7d4574e1562bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-41120550119518165521 : Int) * (16076092711309981738933622383203800102254931522535 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-661057776061442779196195032103007112322641295316478225298858671515735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P04AtanDown ^ 2)) * q11EdgeS000G005082P04AtanH3) = N3.frac (-661057776061442779196195032103007112322641295316478225298858671515735) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-661057776061442779196195032103007112322641295316478225298858671515735 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136043918699055286164017926582044210683154646852946077384237183206174144077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082P04AtanDown ^ 2)) * q11EdgeS000G005082P04AtanH3)) = N3.frac (136043918699055286164017926582044210683154646852946077384237183206174144077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136043918699055286164017926582044210683154646852946077384237183206174144077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136043918699055286164017926582044210683154646852946077384237183206174144077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082P04AtanDown ^ 2)) * q11EdgeS000G005082P04AtanH3)) = q11EdgeS000G005082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P04AtanDown ^ 2) 2 3 q11EdgeS000G005082P04AtanH3 q11EdgeS000G005082P04AtanH2 q11EdgeS000G005082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_27629f62aede3101 : q11EdgeS000G005082P04AtanH1 = N3.frac (822338226227218421249761343983190580940727487565593462473436839695573037689809660343327567307274409) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G005082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P04AtanH1_exact : hsum (-q11EdgeS000G005082P04AtanDown ^ 2) 1 5 = q11EdgeS000G005082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G005082P04AtanDown = N3.frac (6412530711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6412530711 : Int) * (6412530711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41120550119518165521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P04AtanDown ^ 2) = (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) := pow_two q11EdgeS000G005082P04AtanDown
  have hBridge8 : (q11EdgeS000G005082P04AtanDown ^ 2) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P04AtanDown ^ 2)) = N3.frac (-41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P04AtanH1 = N3.frac (822338226227218421249761343983190580940727487565593462473436839695573037689809660343327567307274409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27629f62aede3101
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P04AtanH2 = N3.frac (136043918699055286164017926582044210683154646852946077384237183206174144077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b76551810074c8c6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-41120550119518165521 : Int) * (136043918699055286164017926582044210683154646852946077384237183206174144077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-5594200777320157440670964028994393771251180572617985391393105327185578578983805170945387769117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P04AtanDown ^ 2)) * q11EdgeS000G005082P04AtanH2) = N3.frac (-5594200777320157440670964028994393771251180572617985391393105327185578578983805170945387769117) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-5594200777320157440670964028994393771251180572617985391393105327185578578983805170945387769117 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822338226227218421249761343983190580940727487565593462473436839695573037689809660343327567307274409 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082P04AtanDown ^ 2)) * q11EdgeS000G005082P04AtanH2)) = N3.frac (822338226227218421249761343983190580940727487565593462473436839695573037689809660343327567307274409) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822338226227218421249761343983190580940727487565593462473436839695573037689809660343327567307274409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822338226227218421249761343983190580940727487565593462473436839695573037689809660343327567307274409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082P04AtanDown ^ 2)) * q11EdgeS000G005082P04AtanH2)) = q11EdgeS000G005082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P04AtanDown ^ 2) 1 4 q11EdgeS000G005082P04AtanH2 q11EdgeS000G005082P04AtanH1 q11EdgeS000G005082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5c26114b494a88df : q11EdgeS000G005082P04AtanH0 = N3.frac (994154931396710883016632750518339679194458386032256593313136408550805654635768043151014065592573819850630601862480375132397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G005082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P04AtanH0_exact : hsum (-q11EdgeS000G005082P04AtanDown ^ 2) 0 6 = q11EdgeS000G005082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G005082P04AtanDown = N3.frac (6412530711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6412530711 : Int) * (6412530711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41120550119518165521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P04AtanDown ^ 2) = (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) := pow_two q11EdgeS000G005082P04AtanDown
  have hBridge8 : (q11EdgeS000G005082P04AtanDown ^ 2) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P04AtanDown ^ 2)) = N3.frac (-41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P04AtanH0 = N3.frac (994154931396710883016632750518339679194458386032256593313136408550805654635768043151014065592573819850630601862480375132397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c26114b494a88df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P04AtanH1 = N3.frac (822338226227218421249761343983190580940727487565593462473436839695573037689809660343327567307274409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27629f62aede3101
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-41120550119518165521 : Int) * (822338226227218421249761343983190580940727487565593462473436839695573037689809660343327567307274409 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-11271666748924000896130702819892422478344206994459126667443717343679840715816781399395420279245252192119347027409817363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P04AtanDown ^ 2)) * q11EdgeS000G005082P04AtanH1) = N3.frac (-11271666748924000896130702819892422478344206994459126667443717343679840715816781399395420279245252192119347027409817363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-11271666748924000896130702819892422478344206994459126667443717343679840715816781399395420279245252192119347027409817363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994154931396710883016632750518339679194458386032256593313136408550805654635768043151014065592573819850630601862480375132397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082P04AtanDown ^ 2)) * q11EdgeS000G005082P04AtanH1)) = N3.frac (994154931396710883016632750518339679194458386032256593313136408550805654635768043151014065592573819850630601862480375132397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994154931396710883016632750518339679194458386032256593313136408550805654635768043151014065592573819850630601862480375132397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994154931396710883016632750518339679194458386032256593313136408550805654635768043151014065592573819850630601862480375132397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082P04AtanDown ^ 2)) * q11EdgeS000G005082P04AtanH1)) = q11EdgeS000G005082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P04AtanDown ^ 2) 0 5 q11EdgeS000G005082P04AtanH1 q11EdgeS000G005082P04AtanH0 q11EdgeS000G005082P04AtanH1_exact hBridge33
theorem q11EdgeS000G005082P04AtanP0_exact : (q11EdgeS000G005082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G005082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G005082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3da7ff9cc55aa1bf : q11EdgeS000G005082P04AtanP1 = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G005082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P04AtanP1_exact : (q11EdgeS000G005082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G005082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G005082P04AtanP1 = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3da7ff9cc55aa1bf
  have hBridge2 : q11EdgeS000G005082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082P04AtanDown = N3.frac (6412530711) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6412530711 : Int) * (6412530711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41120550119518165521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P04AtanDown ^ 2) = (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) := pow_two q11EdgeS000G005082P04AtanDown
  have hBridge10 : (q11EdgeS000G005082P04AtanDown ^ 2) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (41120550119518165521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41120550119518165521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P04AtanP0 * (q11EdgeS000G005082P04AtanDown ^ 2)) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41120550119518165521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (41120550119518165521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P04AtanP0 * (q11EdgeS000G005082P04AtanDown ^ 2)) = q11EdgeS000G005082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P04AtanDown ^ 2) 0 q11EdgeS000G005082P04AtanP0 q11EdgeS000G005082P04AtanP1 q11EdgeS000G005082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_df97f4dc2f297e99 : q11EdgeS000G005082P04AtanP2 = N3.frac (1690899642131805416713704989505153201441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G005082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P04AtanP2_exact : (q11EdgeS000G005082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G005082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G005082P04AtanP2 = N3.frac (1690899642131805416713704989505153201441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df97f4dc2f297e99
  have hBridge2 : q11EdgeS000G005082P04AtanP1 = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3da7ff9cc55aa1bf
  have hBridge3 : q11EdgeS000G005082P04AtanDown = N3.frac (6412530711) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6412530711 : Int) * (6412530711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41120550119518165521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P04AtanDown ^ 2) = (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) := pow_two q11EdgeS000G005082P04AtanDown
  have hBridge10 : (q11EdgeS000G005082P04AtanDown ^ 2) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41120550119518165521 : Int) * (41120550119518165521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1690899642131805416713704989505153201441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P04AtanP1 * (q11EdgeS000G005082P04AtanDown ^ 2)) = N3.frac (1690899642131805416713704989505153201441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1690899642131805416713704989505153201441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1690899642131805416713704989505153201441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P04AtanP1 * (q11EdgeS000G005082P04AtanDown ^ 2)) = q11EdgeS000G005082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P04AtanDown ^ 2) 1 q11EdgeS000G005082P04AtanP1 q11EdgeS000G005082P04AtanP2 q11EdgeS000G005082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4fe336d10d5f4ca3 : q11EdgeS000G005082P04AtanP3 = N3.frac (69530723481356234535955526799549100282355180762288493715761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G005082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P04AtanP3_exact : (q11EdgeS000G005082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G005082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G005082P04AtanP3 = N3.frac (69530723481356234535955526799549100282355180762288493715761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4fe336d10d5f4ca3
  have hBridge2 : q11EdgeS000G005082P04AtanP2 = N3.frac (1690899642131805416713704989505153201441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df97f4dc2f297e99
  have hBridge3 : q11EdgeS000G005082P04AtanDown = N3.frac (6412530711) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6412530711 : Int) * (6412530711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41120550119518165521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P04AtanDown ^ 2) = (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) := pow_two q11EdgeS000G005082P04AtanDown
  have hBridge10 : (q11EdgeS000G005082P04AtanDown ^ 2) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1690899642131805416713704989505153201441 : Int) * (41120550119518165521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (69530723481356234535955526799549100282355180762288493715761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P04AtanP2 * (q11EdgeS000G005082P04AtanDown ^ 2)) = N3.frac (69530723481356234535955526799549100282355180762288493715761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69530723481356234535955526799549100282355180762288493715761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (69530723481356234535955526799549100282355180762288493715761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P04AtanP2 * (q11EdgeS000G005082P04AtanDown ^ 2)) = q11EdgeS000G005082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P04AtanDown ^ 2) 2 q11EdgeS000G005082P04AtanP2 q11EdgeS000G005082P04AtanP3 q11EdgeS000G005082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_17ec6880a72ac13c : q11EdgeS000G005082P04AtanP4 = N3.frac (2859141599761467627887101834370828033538861084007876450322707135224091524476481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G005082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P04AtanP4_exact : (q11EdgeS000G005082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G005082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G005082P04AtanP4 = N3.frac (2859141599761467627887101834370828033538861084007876450322707135224091524476481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_17ec6880a72ac13c
  have hBridge2 : q11EdgeS000G005082P04AtanP3 = N3.frac (69530723481356234535955526799549100282355180762288493715761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4fe336d10d5f4ca3
  have hBridge3 : q11EdgeS000G005082P04AtanDown = N3.frac (6412530711) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6412530711 : Int) * (6412530711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41120550119518165521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P04AtanDown ^ 2) = (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) := pow_two q11EdgeS000G005082P04AtanDown
  have hBridge10 : (q11EdgeS000G005082P04AtanDown ^ 2) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69530723481356234535955526799549100282355180762288493715761 : Int) * (41120550119518165521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2859141599761467627887101834370828033538861084007876450322707135224091524476481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P04AtanP3 * (q11EdgeS000G005082P04AtanDown ^ 2)) = N3.frac (2859141599761467627887101834370828033538861084007876450322707135224091524476481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2859141599761467627887101834370828033538861084007876450322707135224091524476481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2859141599761467627887101834370828033538861084007876450322707135224091524476481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P04AtanP3 * (q11EdgeS000G005082P04AtanDown ^ 2)) = q11EdgeS000G005082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P04AtanDown ^ 2) 3 q11EdgeS000G005082P04AtanP3 q11EdgeS000G005082P04AtanP4 q11EdgeS000G005082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_86a2f306f459a8ea : q11EdgeS000G005082P04AtanP5 = N3.frac (117569475451790776634180787403031225235851765954324622393596258546726261989332061033783279029611601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G005082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P04AtanP5_exact : (q11EdgeS000G005082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G005082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G005082P04AtanP5 = N3.frac (117569475451790776634180787403031225235851765954324622393596258546726261989332061033783279029611601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_86a2f306f459a8ea
  have hBridge2 : q11EdgeS000G005082P04AtanP4 = N3.frac (2859141599761467627887101834370828033538861084007876450322707135224091524476481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_17ec6880a72ac13c
  have hBridge3 : q11EdgeS000G005082P04AtanDown = N3.frac (6412530711) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6412530711 : Int) * (6412530711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41120550119518165521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P04AtanDown ^ 2) = (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) := pow_two q11EdgeS000G005082P04AtanDown
  have hBridge10 : (q11EdgeS000G005082P04AtanDown ^ 2) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2859141599761467627887101834370828033538861084007876450322707135224091524476481 : Int) * (41120550119518165521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (117569475451790776634180787403031225235851765954324622393596258546726261989332061033783279029611601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P04AtanP4 * (q11EdgeS000G005082P04AtanDown ^ 2)) = N3.frac (117569475451790776634180787403031225235851765954324622393596258546726261989332061033783279029611601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117569475451790776634180787403031225235851765954324622393596258546726261989332061033783279029611601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (117569475451790776634180787403031225235851765954324622393596258546726261989332061033783279029611601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P04AtanP4 * (q11EdgeS000G005082P04AtanDown ^ 2)) = q11EdgeS000G005082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P04AtanDown ^ 2) 4 q11EdgeS000G005082P04AtanP4 q11EdgeS000G005082P04AtanP5 q11EdgeS000G005082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_55dabb85e3978570 : q11EdgeS000G005082P04AtanP6 = N3.frac (4834521507840823247388939075070874263945702049383066978116117374387245431879368775461337021368879635403797588659809121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G005082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P04AtanP6_exact : (q11EdgeS000G005082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G005082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G005082P04AtanP6 = N3.frac (4834521507840823247388939075070874263945702049383066978116117374387245431879368775461337021368879635403797588659809121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_55dabb85e3978570
  have hBridge2 : q11EdgeS000G005082P04AtanP5 = N3.frac (117569475451790776634180787403031225235851765954324622393596258546726261989332061033783279029611601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_86a2f306f459a8ea
  have hBridge3 : q11EdgeS000G005082P04AtanDown = N3.frac (6412530711) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6412530711 : Int) * (6412530711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41120550119518165521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P04AtanDown ^ 2) = (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanDown) := pow_two q11EdgeS000G005082P04AtanDown
  have hBridge10 : (q11EdgeS000G005082P04AtanDown ^ 2) = N3.frac (41120550119518165521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117569475451790776634180787403031225235851765954324622393596258546726261989332061033783279029611601 : Int) * (41120550119518165521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4834521507840823247388939075070874263945702049383066978116117374387245431879368775461337021368879635403797588659809121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P04AtanP5 * (q11EdgeS000G005082P04AtanDown ^ 2)) = N3.frac (4834521507840823247388939075070874263945702049383066978116117374387245431879368775461337021368879635403797588659809121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4834521507840823247388939075070874263945702049383066978116117374387245431879368775461337021368879635403797588659809121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4834521507840823247388939075070874263945702049383066978116117374387245431879368775461337021368879635403797588659809121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P04AtanP5 * (q11EdgeS000G005082P04AtanDown ^ 2)) = q11EdgeS000G005082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P04AtanDown ^ 2) 5 q11EdgeS000G005082P04AtanP5 q11EdgeS000G005082P04AtanP6 q11EdgeS000G005082P04AtanP5_exact hBridge19
def q11EdgeS000G005082P04AtanSeries : QI := ⟨((100190497843229754683934585861481964803747465117811680630739264139783353150602369110376382574699743856836141277408011657166160586852309787998723401178936021961 : Rat) / (5005 * 2 ^ 520)), ((100190497858854106178266127003418027523217128385604742567839379853595361243183262475584776545652825929407019847416966316268687754144814797221315185390937926711 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G005082P04AtanShifted : QI := ⟨((100190497843229754683934585861481964803747465117811680630739264139783353150602369110376382574699743856836141277408011657166160586852309787998723401178936021961 : Rat) / (5005 * 2 ^ 520)), ((100190497858854106178266127003418027523217128385604742567839379853595361243183262475584776545652825929407019847416966316268687754144814797221315185390937926711 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G005082P04AtanPositive : QI := ⟨((512786195208003263119229126774035810419768047899764157487078429309099629295084482486676010371828493248325503066059738511820023660684664161599478427874168810021272091188531173 : Rat) / (95462799072265625 * 2 ^ 520)), ((512786195208301273975480410836694507868082346472615319340261869038920932033801163345255026161875495152331591438743938889823257518098497956105781846206430017801248602743107611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G005082P04AtanValue : QI := ⟨((860348184085 : Rat) / 549755813888), ((430174092043 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f4cbb21a0d4341aa : q11EdgeS000G005082P04AtanSeries.lo = N3.frac (100190497843229754683934585861481964803747465117811680630739264139783353150602369110376382574699743856836141277408011657166160586852309787998723401178936021961) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_973a84c137ef68cf : q11EdgeS000G005082P04AtanSeries.hi = N3.frac (100190497858854106178266127003418027523217128385604742567839379853595361243183262475584776545652825929407019847416966316268687754144814797221315185390937926711) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P04AtanSeries_exact : atser q11EdgeS000G005082P04AtanRatio = q11EdgeS000G005082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G005082P04AtanRatio q11EdgeS000G005082P04AtanDown q11EdgeS000G005082P04AtanUp q11EdgeS000G005082P04AtanH0 q11EdgeS000G005082P04AtanP6 q11EdgeS000G005082P04AtanSeries
    q11EdgeS000G005082P04AtanDown_exact q11EdgeS000G005082P04AtanUp_exact q11EdgeS000G005082P04AtanH0_exact q11EdgeS000G005082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P04AtanDown = N3.frac (6412530711) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G005082P04AtanUp = N3.frac (801566339) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G005082P04AtanH0 = N3.frac (994154931396710883016632750518339679194458386032256593313136408550805654635768043151014065592573819850630601862480375132397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c26114b494a88df
  have hBridge7 : q11EdgeS000G005082P04AtanP6 = N3.frac (4834521507840823247388939075070874263945702049383066978116117374387245431879368775461337021368879635403797588659809121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_55dabb85e3978570
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6412530711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6412530711 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G005082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (6412530711 : Int) * (994154931396710883016632750518339679194458386032256593313136408550805654635768043151014065592573819850630601862480375132397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (6375049029073506661732085836507254361564352141443338841252724459564284264144322095778250906405348033326750167159569204171296453544267 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanH0) = N3.frac (6375049029073506661732085836507254361564352141443338841252724459564284264144322095778250906405348033326750167159569204171296453544267) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6412530711 : Int) * (4834521507840823247388939075070874263945702049383066978116117374387245431879368775461337021368879635403797588659809121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (31001517642019306373404322380599915719171334428124555600539567587338896138620910719940286842649203921689334923308771319810415031 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanP6) = N3.frac (31001517642019306373404322380599915719171334428124555600539567587338896138620910719940286842649203921689334923308771319810415031) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (31001517642019306373404322380599915719171334428124555600539567587338896138620910719940286842649203921689334923308771319810415031 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (31001517642019306373404322380599915719171334428124555600539567587338896138620910719940286842649203921689334923308771319810415031 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanP6) / (13 : Rat)) = N3.frac (31001517642019306373404322380599915719171334428124555600539567587338896138620910719940286842649203921689334923308771319810415031) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6375049029073506661732085836507254361564352141443338841252724459564284264144322095778250906405348033326750167159569204171296453544267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (31001517642019306373404322380599915719171334428124555600539567587338896138620910719940286842649203921689334923308771319810415031 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (100190497843229754683934585861481964803747465117811680630739264139783353150602369110376382574699743856836141277408011657166160586852309787998723401178936021961 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanH0) - ((q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanP6) / (13 : Rat))) = N3.frac (100190497843229754683934585861481964803747465117811680630739264139783353150602369110376382574699743856836141277408011657166160586852309787998723401178936021961) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6375049029073506661732085836507254361564352141443338841252724459564284264144322095778250906405348033326750167159569204171296453544267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (31001517642019306373404322380599915719171334428124555600539567587338896138620910719940286842649203921689334923308771319810415031 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (100190497843229754683934585885353133388102331025333008863801199243545280660258276922791849616950693883574242531762032526006047606553097678946477317432955595831 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanH0) + ((q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanP6) / (13 : Rat))) = N3.frac (100190497843229754683934585885353133388102331025333008863801199243545280660258276922791849616950693883574242531762032526006047606553097678946477317432955595831) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((801566339 : Int) * 1099511627776 - (6412530711 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G005082P04AtanUp - q11EdgeS000G005082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((100190497843229754683934585885353133388102331025333008863801199243545280660258276922791849616950693883574242531762032526006047606553097678946477317432955595831 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (100190497858854106178266127003418027523217128385604742567839379853595361243183262475584776545652825929407019847416966316268687754144814797221315185390937926711 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanH0) + ((q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G005082P04AtanUp - q11EdgeS000G005082P04AtanDown)) = N3.frac (100190497858854106178266127003418027523217128385604742567839379853595361243183262475584776545652825929407019847416966316268687754144814797221315185390937926711) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G005082P04AtanSeries.lo = N3.frac (100190497843229754683934585861481964803747465117811680630739264139783353150602369110376382574699743856836141277408011657166160586852309787998723401178936021961) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4cbb21a0d4341aa
  have hBridge52 : q11EdgeS000G005082P04AtanSeries.hi = N3.frac (100190497858854106178266127003418027523217128385604742567839379853595361243183262475584776545652825929407019847416966316268687754144814797221315185390937926711) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_973a84c137ef68cf
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (100190497843229754683934585861481964803747465117811680630739264139783353150602369110376382574699743856836141277408011657166160586852309787998723401178936021961 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (100190497843229754683934585861481964803747465117811680630739264139783353150602369110376382574699743856836141277408011657166160586852309787998723401178936021961 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanH0) - ((q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanP6) / (13 : Rat))) = q11EdgeS000G005082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (100190497858854106178266127003418027523217128385604742567839379853595361243183262475584776545652825929407019847416966316268687754144814797221315185390937926711 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (100190497858854106178266127003418027523217128385604742567839379853595361243183262475584776545652825929407019847416966316268687754144814797221315185390937926711 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanH0) + ((q11EdgeS000G005082P04AtanDown * q11EdgeS000G005082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G005082P04AtanUp - q11EdgeS000G005082P04AtanDown)) = q11EdgeS000G005082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3bcb608fdfaa9e03 : q11EdgeS000G005082P04AtanShifted.lo = N3.frac (100190497843229754683934585861481964803747465117811680630739264139783353150602369110376382574699743856836141277408011657166160586852309787998723401178936021961) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7eaed404f52b1e3f : q11EdgeS000G005082P04AtanShifted.hi = N3.frac (100190497858854106178266127003418027523217128385604742567839379853595361243183262475584776545652825929407019847416966316268687754144814797221315185390937926711) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P04AtanShifted_exact : atanS q11EdgeS000G005082P04AtanReduced = q11EdgeS000G005082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G005082P04AtanReduced q11EdgeS000G005082P04AtanRatio q11EdgeS000G005082P04AtanIndex q11EdgeS000G005082P04AtanSeries q11EdgeS000G005082P04AtanShifted
    q11EdgeS000G005082P04AtanIndex_exact q11EdgeS000G005082P04AtanRatio_exact q11EdgeS000G005082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P04AtanSeries.lo = N3.frac (100190497843229754683934585861481964803747465117811680630739264139783353150602369110376382574699743856836141277408011657166160586852309787998723401178936021961) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4cbb21a0d4341aa
  have hBridge5 : q11EdgeS000G005082P04AtanSeries.hi = N3.frac (100190497858854106178266127003418027523217128385604742567839379853595361243183262475584776545652825929407019847416966316268687754144814797221315185390937926711) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_973a84c137ef68cf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (100190497843229754683934585861481964803747465117811680630739264139783353150602369110376382574699743856836141277408011657166160586852309787998723401178936021961 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (100190497843229754683934585861481964803747465117811680630739264139783353150602369110376382574699743856836141277408011657166160586852309787998723401178936021961 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G005082P04AtanSeries.lo) = N3.frac (100190497843229754683934585861481964803747465117811680630739264139783353150602369110376382574699743856836141277408011657166160586852309787998723401178936021961) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (100190497858854106178266127003418027523217128385604742567839379853595361243183262475584776545652825929407019847416966316268687754144814797221315185390937926711 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (100190497858854106178266127003418027523217128385604742567839379853595361243183262475584776545652825929407019847416966316268687754144814797221315185390937926711 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G005082P04AtanSeries.hi) = N3.frac (100190497858854106178266127003418027523217128385604742567839379853595361243183262475584776545652825929407019847416966316268687754144814797221315185390937926711) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G005082P04AtanShifted.lo = N3.frac (100190497843229754683934585861481964803747465117811680630739264139783353150602369110376382574699743856836141277408011657166160586852309787998723401178936021961) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bcb608fdfaa9e03
  have hBridge17 : q11EdgeS000G005082P04AtanShifted.hi = N3.frac (100190497858854106178266127003418027523217128385604742567839379853595361243183262475584776545652825929407019847416966316268687754144814797221315185390937926711) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7eaed404f52b1e3f
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (100190497843229754683934585861481964803747465117811680630739264139783353150602369110376382574699743856836141277408011657166160586852309787998723401178936021961 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (100190497843229754683934585861481964803747465117811680630739264139783353150602369110376382574699743856836141277408011657166160586852309787998723401178936021961 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G005082P04AtanSeries.lo) = q11EdgeS000G005082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (100190497858854106178266127003418027523217128385604742567839379853595361243183262475584776545652825929407019847416966316268687754144814797221315185390937926711 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (100190497858854106178266127003418027523217128385604742567839379853595361243183262475584776545652825929407019847416966316268687754144814797221315185390937926711 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G005082P04AtanSeries.hi) = q11EdgeS000G005082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G005082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ebe240dd48cb2bbd : q11EdgeS000G005082P04AtanPositive.lo = N3.frac (512786195208003263119229126774035810419768047899764157487078429309099629295084482486676010371828493248325503066059738511820023660684664161599478427874168810021272091188531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4383180fa69ee940 : q11EdgeS000G005082P04AtanPositive.hi = N3.frac (512786195208301273975480410836694507868082346472615319340261869038920932033801163345255026161875495152331591438743938889823257518098497956105781846206430017801248602743107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P04AtanPositive_exact : atanP q11EdgeS000G005082P04AtanMagnitude = q11EdgeS000G005082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G005082P04AtanMagnitude q11EdgeS000G005082P04AtanReduced q11EdgeS000G005082P04AtanShifted q11EdgeS000G005082P04AtanPositive
    q11EdgeS000G005082P04AtanReduced_exact q11EdgeS000G005082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P04AtanMagnitude = N3.frac (129404998475428554019) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (1 : Int) * 754711006250000000 < (129404998475428554019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128650287469178554018 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G005082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G005082P04AtanShifted.lo = N3.frac (100190497843229754683934585861481964803747465117811680630739264139783353150602369110376382574699743856836141277408011657166160586852309787998723401178936021961) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bcb608fdfaa9e03
  have hBridge24 : q11EdgeS000G005082P04AtanShifted.hi = N3.frac (100190497858854106178266127003418027523217128385604742567839379853595361243183262475584776545652825929407019847416966316268687754144814797221315185390937926711) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7eaed404f52b1e3f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (100190497858854106178266127003418027523217128385604742567839379853595361243183262475584776545652825929407019847416966316268687754144814797221315185390937926711 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512786195208003263119229126774035810419768047899764157487078429309099629295084482486676010371828493248325503066059738511820023660684664161599478427874168810021272091188531173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082P04AtanShifted.hi) = N3.frac (512786195208003263119229126774035810419768047899764157487078429309099629295084482486676010371828493248325503066059738511820023660684664161599478427874168810021272091188531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (100190497843229754683934585861481964803747465117811680630739264139783353150602369110376382574699743856836141277408011657166160586852309787998723401178936021961 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512786195208301273975480410836694507868082346472615319340261869038920932033801163345255026161875495152331591438743938889823257518098497956105781846206430017801248602743107611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082P04AtanShifted.lo) = N3.frac (512786195208301273975480410836694507868082346472615319340261869038920932033801163345255026161875495152331591438743938889823257518098497956105781846206430017801248602743107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G005082P04AtanPositive.lo = N3.frac (512786195208003263119229126774035810419768047899764157487078429309099629295084482486676010371828493248325503066059738511820023660684664161599478427874168810021272091188531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebe240dd48cb2bbd
  have hBridge46 : q11EdgeS000G005082P04AtanPositive.hi = N3.frac (512786195208301273975480410836694507868082346472615319340261869038920932033801163345255026161875495152331591438743938889823257518098497956105781846206430017801248602743107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4383180fa69ee940
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (512786195208003263119229126774035810419768047899764157487078429309099629295084482486676010371828493248325503066059738511820023660684664161599478427874168810021272091188531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512786195208003263119229126774035810419768047899764157487078429309099629295084482486676010371828493248325503066059738511820023660684664161599478427874168810021272091188531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082P04AtanShifted.hi) = q11EdgeS000G005082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (512786195208301273975480410836694507868082346472615319340261869038920932033801163345255026161875495152331591438743938889823257518098497956105781846206430017801248602743107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512786195208301273975480410836694507868082346472615319340261869038920932033801163345255026161875495152331591438743938889823257518098497956105781846206430017801248602743107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082P04AtanShifted.lo) = q11EdgeS000G005082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G005082P04AtanValue_exact : atanI q11EdgeS000G005082P04AtanArgument = q11EdgeS000G005082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G005082P04AtanArgument q11EdgeS000G005082P04AtanMagnitude q11EdgeS000G005082P04AtanPositive q11EdgeS000G005082P04AtanValue
    q11EdgeS000G005082P04AtanMagnitude_exact q11EdgeS000G005082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P04AtanArgument = N3.frac (129404998475428554019) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (0 : Int) * 754711006250000000 ≤ (129404998475428554019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129404998475428554019 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G005082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082P04AtanPositive.lo = N3.frac (512786195208003263119229126774035810419768047899764157487078429309099629295084482486676010371828493248325503066059738511820023660684664161599478427874168810021272091188531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebe240dd48cb2bbd
  have hBridge10 : q11EdgeS000G005082P04AtanPositive.hi = N3.frac (512786195208301273975480410836694507868082346472615319340261869038920932033801163345255026161875495152331591438743938889823257518098497956105781846206430017801248602743107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4383180fa69ee940
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1720696368170 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (512786195208003263119229126774035810419768047899764157487078429309099629295084482486676010371828493248325503066059738511820023660684664161599478427874168810021272091188531173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 284506722237793438647003140395836131335754666860324191334584562915551983498440361006382115738130889899411370762499294217314293090206848239942639125649586168901416527748661248 rfl
  have hInt13 : (512786195208003263119229126774035810419768047899764157487078429309099629295084482486676010371828493248325503066059738511820023660684664161599478427874168810021272091188531173 : Int) * 1099511627776 < ((1720696368170 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 43159677612610362541317148256606543801131201948586594092692903030871009521667561937433220503692116231392386318669468890708354290036279604695546486046951431098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G005082P04AtanPositive.lo) = N3.frac (1720696368170) 1099511627776 := root129_rdn_cert (1720696368170 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1720696368172 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (512786195208301273975480410836694507868082346472615319340261869038920932033801163345255026161875495152331591438743938889823257518098497956105781846206430017801248602743107611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 284506724039158522482713661463345507290123488617973950769917320816393578578447343693152502518613405833119705696620694266371526768308078178362053294934778047319828135344603135 rfl
  have hInt17 : (512786195208301273975480410836694507868082346472615319340261869038920932033801163345255026161875495152331591438743938889823257518098497956105781846206430017801248602743107611 : Int) * 1099511627776 ≤ (1720696368172 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43159675811245278705606627189097167846762380190936834657360145130029414441660579250662833723209600297684051384548068841651120611935049666276132316761759552680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G005082P04AtanPositive.hi) = N3.frac (1720696368172) 1099511627776 := root129_rup_cert (1720696368172 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G005082P04AtanValue.lo = N3.frac (860348184085) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G005082P04AtanValue.hi = N3.frac (430174092043) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720696368170 : Int) * 549755813888 = (860348184085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G005082P04AtanPositive.lo) = q11EdgeS000G005082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720696368172 : Int) * 274877906944 = (430174092043 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G005082P04AtanPositive.hi) = q11EdgeS000G005082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G005082P04 : EV := ⟨⟨((-221381292481 : Rat) / 274877906944), ((-885525168691 : Rat) / 1099511627776)⟩, ⟨((554853273457 : Rat) / 1099511627776), ((554853274201 : Rat) / 1099511627776)⟩, ⟨((860348184085 : Rat) / 549755813888), ((430174092043 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G005082P04AtU_exact : edge q11EdgeS000G005082P04U q11EdgeS000G005082Y = q11EdgeS000G005082P04 := by
  refine q11Edge082_exact q11EdgeS000G005082P04U q11EdgeS000G005082Y q11EdgeS000G005082P04LogArgument q11EdgeS000G005082P04AtanArgument q11EdgeS000G005082P04LogValue q11EdgeS000G005082P04AtanValue q11EdgeS000G005082P04
    q11EdgeS000G005082P04LogArgument_exact q11EdgeS000G005082P04AtanArgument_exact q11EdgeS000G005082P04LogValue_exact q11EdgeS000G005082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P04U = N3.frac (129404998475428554019) (78126390273907405000) := rfl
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
  have hInt18 : (0 : Int) * 78126390273907405000 ≤ (129404998475428554019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129404998475428554019 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G005082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15625278054781481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15625278054781480 rfl
  have hInt22 : (0 : Int) * 15625278054781481 ≤ (150942201250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150942201250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G005082P04LogValue.lo = N3.frac (554853273457) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G005082P04LogValue.hi = N3.frac (554853274201) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (554853273457 : Int) * (1099511627776 : Int) = (554853273457 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P04LogValue.lo) = N3.frac (554853273457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (554853274201 : Int) * (1099511627776 : Int) = (554853274201 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P04LogValue.hi) = N3.frac (554853274201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G005082P04AtanValue.lo = N3.frac (860348184085) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G005082P04AtanValue.hi = N3.frac (430174092043) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((554853273457 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544658354319 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P04LogValue.lo) - (1 : Rat)) = N3.frac (-544658354319) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (129404998475428554019 : Int) * (-544658354319 : Int) * (85900874542326985371450081280000 : Int) = (-70481513510279620190250333458061 : Int) * 78126390273907405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P04LogValue.lo) - (1 : Rat))) = N3.frac (-70481513510279620190250333458061) (85900874542326985371450081280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (536880465889543658571563008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (150942201250000 : Int) * (860348184085 : Int) * (536880465889543658571563008 : Int) = (8116428046701882319140625 : Int) * 15625278054781481 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G005082Y * q11EdgeS000G005082P04AtanValue.lo) = N3.frac (8116428046701882319140625) (536880465889543658571563008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (536880465889543658571563008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-70481513510279620190250333458061 : Int) * 536880465889543658571563008 + (8116428046701882319140625 : Int) * 85900874542326985371450081280000) * (85900874542326985371450081280000 : Int) = (-69182885022807319019187833458061 : Int) * 85900874542326985371450081280000 * 536880465889543658571563008 := rfl
  have hBridge57 : ((q11EdgeS000G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P04AtanValue.lo)) = N3.frac (-69182885022807319019187833458061) (85900874542326985371450081280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((554853274201 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544658353575 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P04LogValue.hi) - (1 : Rat)) = N3.frac (-544658353575) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3436034981693079414858003251200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (129404998475428554019 : Int) * (-544658353575 : Int) * (3436034981693079414858003251200 : Int) = (-2819260536560092052981259570717 : Int) * 78126390273907405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2819260536560092052981259570717) (3436034981693079414858003251200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268440232944771829285781504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (150942201250000 : Int) * (430174092043 : Int) * (268440232944771829285781504 : Int) = (4058214023355658103359375 : Int) * 15625278054781481 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G005082Y * q11EdgeS000G005082P04AtanValue.hi) = N3.frac (4058214023355658103359375) (268440232944771829285781504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3436034981693079414858003251200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268440232944771829285781504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3436034981693079414858003251200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2819260536560092052981259570717 : Int) * 268440232944771829285781504 + (4058214023355658103359375 : Int) * 3436034981693079414858003251200) * (3436034981693079414858003251200 : Int) = (-2767315397061139629258259570717 : Int) * 3436034981693079414858003251200 * 268440232944771829285781504 := rfl
  have hBridge77 : ((q11EdgeS000G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P04AtanValue.hi)) = N3.frac (-2767315397061139629258259570717) (3436034981693079414858003251200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (85900874542326985371450081280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-885525169924 : Int) * 85900874542326985371450081280000 ≤ (-69182885022807319019187833458061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47583231430256940788166284017664 rfl
  have hInt80 : (-69182885022807319019187833458061 : Int) * 1099511627776 < ((-885525169924 : Int)+1) * 85900874542326985371450081280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38317643112070044583283797262335 rfl
  have hBridge81 : (rdn ((q11EdgeS000G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P04AtanValue.lo))) = N3.frac (-885525169924) 1099511627776 := root129_rdn_cert (-885525169924 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3436034981693079414858003251200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-885525168691 : Int)-1) * 3436034981693079414858003251200 < (-2767315397061139629258259570717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3095880251715844153384797995007 rfl
  have hInt84 : (-2767315397061139629258259570717 : Int) * 1099511627776 ≤ (-885525168691 : Int) * 3436034981693079414858003251200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340154729977235261473205256192 rfl
  have hBridge85 : (rup ((q11EdgeS000G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P04AtanValue.hi))) = N3.frac (-885525168691) 1099511627776 := root129_rup_cert (-885525168691 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G005082P04.g.lo = N3.frac (-221381292481) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-885525169924 : Int) * 274877906944 = (-221381292481 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P04AtanValue.lo))) = q11EdgeS000G005082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G005082P04.g.hi = N3.frac (-885525168691) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-885525168691 : Int) * 1099511627776 = (-885525168691 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P04AtanValue.hi))) = q11EdgeS000G005082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G005082P04.l.lo = N3.frac (554853273457) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (554853273457 : Int) * 1099511627776 = (554853273457 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P04LogValue.lo) = q11EdgeS000G005082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G005082P04.l.hi = N3.frac (554853274201) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (554853274201 : Int) * 1099511627776 = (554853274201 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P04LogValue.hi) = q11EdgeS000G005082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G005082P04.a.lo = N3.frac (860348184085) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (860348184085 : Int) * 549755813888 = (860348184085 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G005082P04AtanValue.lo = q11EdgeS000G005082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G005082P04.a.hi = N3.frac (430174092043) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (430174092043 : Int) * 274877906944 = (430174092043 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G005082P04AtanValue.hi = q11EdgeS000G005082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G005082P04_exact : edge (q11EdgeS000G005082X - pinnedEdge 4) q11EdgeS000G005082Y = q11EdgeS000G005082P04 := by
  rw [q11EdgeS000G005082P04U_exact]
  exact q11EdgeS000G005082P04AtU_exact

end Li2Lean.P0.Q11Data
end
