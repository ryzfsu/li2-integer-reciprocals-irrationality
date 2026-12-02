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
def q11EdgeS000G005082P08U : Rat := ((90341803338474851519 : Rat) / 78126390273907405000)
def q11EdgeS000G005082P08LogArgument : Rat := ((8162211019150620714871785124809096607361 : Rat) / 6103732857230893568861166513834025000000)
def q11EdgeS000G005082P08AtanArgument : Rat := ((90341803338474851519 : Rat) / 754711006250000000)
theorem q11EdgeS000G005082P08U_exact : q11EdgeS000G005082X - pinnedEdge 8 = q11EdgeS000G005082P08U := by
  have hBridge1 : q11EdgeS000G005082X = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187999791180859107769 : Int) * 32 - (40 : Int) * 78126390273907405000) * (78126390273907405000 : Int) = (90341803338474851519 : Int) * 78126390273907405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G005082X - pinnedEdge 8) = N3.frac (90341803338474851519) (78126390273907405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G005082P08U = N3.frac (90341803338474851519) (78126390273907405000) := rfl
  have hInt9 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (90341803338474851519 : Int) * 78126390273907405000 = (90341803338474851519 : Int) * 78126390273907405000 := rfl
  have hBridge12 : (q11EdgeS000G005082X - pinnedEdge 8) = q11EdgeS000G005082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G005082P08LogArgument_exact : q11EdgeS000G005082P08U ^ 2 + q11EdgeS000G005082Y ^ 2 = q11EdgeS000G005082P08LogArgument := by
  have hBridge1 : q11EdgeS000G005082P08U = N3.frac (90341803338474851519) (78126390273907405000) := rfl
  have hInt2 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90341803338474851519 : Int) * (90341803338474851519 : Int) * (6103732857230893568861166513834025000000 : Int) = (8161641430447665827332722624809096607361 : Int) * 78126390273907405000 * 78126390273907405000 := rfl
  have hBridge6 : (q11EdgeS000G005082P08U * q11EdgeS000G005082P08U) = N3.frac (8161641430447665827332722624809096607361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P08U ^ 2) = (q11EdgeS000G005082P08U * q11EdgeS000G005082P08U) := pow_two q11EdgeS000G005082P08U
  have hBridge8 : (q11EdgeS000G005082P08U ^ 2) = N3.frac (8161641430447665827332722624809096607361) (6103732857230893568861166513834025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((8161641430447665827332722624809096607361 : Int) * 244149314289235742754446660553361 + (22783548118195501562500000000 : Int) * 6103732857230893568861166513834025000000) * (6103732857230893568861166513834025000000 : Int) = (8162211019150620714871785124809096607361 : Int) * 6103732857230893568861166513834025000000 * 244149314289235742754446660553361 := rfl
  have hBridge21 : ((q11EdgeS000G005082P08U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = N3.frac (8162211019150620714871785124809096607361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G005082P08LogArgument = N3.frac (8162211019150620714871785124809096607361) (6103732857230893568861166513834025000000) := rfl
  have hInt23 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8162211019150620714871785124809096607361 : Int) * 6103732857230893568861166513834025000000 = (8162211019150620714871785124809096607361 : Int) * 6103732857230893568861166513834025000000 := rfl
  have hBridge26 : ((q11EdgeS000G005082P08U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = q11EdgeS000G005082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G005082P08AtanArgument_exact : q11EdgeS000G005082P08U / q11EdgeS000G005082Y = q11EdgeS000G005082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G005082P08U = N3.frac (90341803338474851519) (78126390273907405000) := rfl
  have hBridge2 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (150942201250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90341803338474851519 : Int) * 15625278054781481 * (754711006250000000 : Int) = (90341803338474851519 : Int) * 78126390273907405000 * (150942201250000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G005082P08U / q11EdgeS000G005082Y) = N3.frac (90341803338474851519) (754711006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G005082P08AtanArgument = N3.frac (90341803338474851519) (754711006250000000) := rfl
  have hInt10 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (90341803338474851519 : Int) * 754711006250000000 = (90341803338474851519 : Int) * 754711006250000000 := rfl
  have hBridge13 : (q11EdgeS000G005082P08U / q11EdgeS000G005082Y) = q11EdgeS000G005082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G005082P08LogK : Int := 1
def q11EdgeS000G005082P08LogDown : Rat := ((367580222375 : Rat) / 549755813888)
def q11EdgeS000G005082P08LogUp : Rat := ((735160444751 : Rat) / 1099511627776)
def q11EdgeS000G005082P08LogY : Rat := ((-182175591513 : Rat) / 917336036263)
theorem q11EdgeS000G005082P08LogK_exact : logRed q11EdgeS000G005082P08LogArgument = q11EdgeS000G005082P08LogK := by
  have hBridge1 : q11EdgeS000G005082P08LogArgument = N3.frac (8162211019150620714871785124809096607361) (6103732857230893568861166513834025000000) := rfl
  have hInt2 : (6103732857230893568861166513834025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (810200731923023560665646485779163866241 : Int) * 8162211019150620714871785124809096607361 + (-1083440166289676398504851040987150256684 : Int) * 6103732857230893568861166513834025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G005082P08LogArgument.num = (8162211019150620714871785124809096607361 : Int) ∧ q11EdgeS000G005082P08LogArgument.den = (6103732857230893568861166513834025000000 : Nat) := N3.canonical hInt2 (810200731923023560665646485779163866241) (-1083440166289676398504851040987150256684) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8162211019150620714871785124809096607361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8162211019150620714871785124809096607361 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8162211019150620714871785124809096607361 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6103732857230893568861166513834025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6103732857230893568861166513834025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6103732857230893568861166513834025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8162211019150620714871785124809096607361 : Int) * 1 * (6103732857230893568861166513834025000000 : Int) = (8162211019150620714871785124809096607361 : Int) * 6103732857230893568861166513834025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G005082P08LogArgument / pow2z (0 : Int)) = N3.frac (8162211019150620714871785124809096607361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6103732857230893568861166513834025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103732857230893568861166513834024999999 rfl
  have hInt41 : (4 : Int) * 6103732857230893568861166513834025000000 < (8162211019150620714871785124809096607361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71701628528287869170689319091189822082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G005082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 132 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G005082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G005082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8162211019150620714871785124809096607361 : Int) - (Nat.log2 6103732857230893568861166513834025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G005082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G005082P08LogDown_exact : rdn (q11EdgeS000G005082P08LogArgument / pow2z q11EdgeS000G005082P08LogK) = q11EdgeS000G005082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G005082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G005082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P08LogArgument = N3.frac (8162211019150620714871785124809096607361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12207465714461787137722333027668050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8162211019150620714871785124809096607361 : Int) * 1 * (12207465714461787137722333027668050000000 : Int) = (8162211019150620714871785124809096607361 : Int) * 6103732857230893568861166513834025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P08LogArgument / pow2z q11EdgeS000G005082P08LogK) = N3.frac (8162211019150620714871785124809096607361) (12207465714461787137722333027668050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12207465714461787137722333027668050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735160444750 : Int) * 12207465714461787137722333027668050000000 ≤ (8162211019150620714871785124809096607361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3398952081681383085695438646294753659136 rfl
  have hInt18 : (8162211019150620714871785124809096607361 : Int) * 1099511627776 < ((735160444750 : Int)+1) * 12207465714461787137722333027668050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8808513632780404052026894381373296340863 rfl
  have hBridge19 : (rdn (q11EdgeS000G005082P08LogArgument / pow2z q11EdgeS000G005082P08LogK)) = N3.frac (735160444750) 1099511627776 := root129_rdn_cert (735160444750 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082P08LogDown = N3.frac (367580222375) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735160444750 : Int) * 549755813888 = (367580222375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G005082P08LogArgument / pow2z q11EdgeS000G005082P08LogK)) = q11EdgeS000G005082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082P08LogUp_exact : rup (q11EdgeS000G005082P08LogArgument / pow2z q11EdgeS000G005082P08LogK) = q11EdgeS000G005082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G005082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G005082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P08LogArgument = N3.frac (8162211019150620714871785124809096607361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12207465714461787137722333027668050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8162211019150620714871785124809096607361 : Int) * 1 * (12207465714461787137722333027668050000000 : Int) = (8162211019150620714871785124809096607361 : Int) * 6103732857230893568861166513834025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P08LogArgument / pow2z q11EdgeS000G005082P08LogK) = N3.frac (8162211019150620714871785124809096607361) (12207465714461787137722333027668050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12207465714461787137722333027668050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735160444751 : Int)-1) * 12207465714461787137722333027668050000000 < (8162211019150620714871785124809096607361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3398952081681383085695438646294753659135 rfl
  have hInt18 : (8162211019150620714871785124809096607361 : Int) * 1099511627776 ≤ (735160444751 : Int) * 12207465714461787137722333027668050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8808513632780404052026894381373296340864 rfl
  have hBridge19 : (rup (q11EdgeS000G005082P08LogArgument / pow2z q11EdgeS000G005082P08LogK)) = N3.frac (735160444751) 1099511627776 := root129_rup_cert (735160444751 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082P08LogUp = N3.frac (735160444751) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735160444751 : Int) * 1099511627776 = (735160444751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G005082P08LogArgument / pow2z q11EdgeS000G005082P08LogK)) = q11EdgeS000G005082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082P08LogY_exact : logCoordinate q11EdgeS000G005082P08LogDown = q11EdgeS000G005082P08LogY := by
  have hBridge1 : q11EdgeS000G005082P08LogDown = N3.frac (367580222375) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367580222375 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182175591513 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G005082P08LogDown - (1 : Rat)) = N3.frac (-182175591513) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367580222375 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (917336036263 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G005082P08LogDown + (1 : Rat)) = N3.frac (917336036263) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182175591513 : Int) * 549755813888 * (917336036263 : Int) = (-182175591513 : Int) * 549755813888 * (917336036263 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G005082P08LogDown - (1 : Rat)) / (q11EdgeS000G005082P08LogDown + (1 : Rat))) = N3.frac (-182175591513) (917336036263) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G005082P08LogDown = ((q11EdgeS000G005082P08LogDown - (1 : Rat)) / (q11EdgeS000G005082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G005082P08LogDown = N3.frac (-182175591513) (917336036263) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G005082P08LogY = N3.frac (-182175591513) (917336036263) := rfl
  have hInt23 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182175591513 : Int) * 917336036263 = (-182175591513 : Int) * 917336036263 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G005082P08LogDown = q11EdgeS000G005082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G005082P08LogH0 : Rat := ((164647303528378958056230758908585345121823083863672619292717800305297836550988938871302892477369296003589388998221161568588 : Rat) / 162459560664524384978423328986869442806679980789168044775299687295561826741777344970693388234349260039582140578734133986865)
def q11EdgeS000G005082P08LogH1 : Rat := ((197759408288240736820481706325713039798813441513517995514385541731511695801368298830977571840764001 : Rat) / 579174750404344473709606500278913246262885662070619415518261726791579208758189905939475131286882755)
def q11EdgeS000G005082P08LogH2 : Rat := ((47217526238664497847314314973890146271200170462701304212790561653956219488 : Rat) / 229420095638869203653433457998748563138192472983020368403440758967378096465)
def q11EdgeS000G005082P08LogH3 : Rat := ((8036093014857701619965153595604875251627469478231 : Rat) / 54526113487719211959713843776352400164111383329197)
def q11EdgeS000G005082P08LogH4 : Rat := ((9555250952981835499719380 : Rat) / 83309034939244493049511731)
def q11EdgeS000G005082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082P08LogP1 : Rat := ((33187946143111437629169 : Rat) / 841505403426712051005169)
def q11EdgeS000G005082P08LogP2 : Rat := ((1101439769198065348519341174035528807559630561 : Rat) / 708131343996353402074205763329251950183264718561)
def q11EdgeS000G005082P08LogP3 : Rat := ((36554523740026484923006302632554047118790394669932523097311357433809 : Rat) / 595896352308751178320606384412333930229071358397455502346599373941241809)
def q11EdgeS000G005082P08LogP4 : Rat := ((1213169565171087464479325151807851380184516287981608754890739973278646489699327818805174721 : Rat) / 501450000350081795419572727514210602825009231229973519929230932287081566024406844969242537910721)
def q11EdgeS000G005082P08LogP5 : Rat := ((40262606191359972092004921298091382186046481940087576492706901010508536928331526690433158522033627788217051036849 : Rat) / 421972884842920480463437218147712838458909041010826090325453733235225524004616480443359449959348727375538027477231516849)
def q11EdgeS000G005082P08LogP6 : Rat := ((1336233205860159875093572624953789474252279986277771941763985998045767793887009600361390849371853634049615475334438025824534125816248481 : Rat) / 355092462694875305769228951912801787484698624734597020276402159984033528448693184378583325183867247257486547233548333415427007567507657009592481)
theorem q11EdgeS000G005082P08LogH6_exact : hsum (q11EdgeS000G005082P08LogY ^ 2) 6 0 = q11EdgeS000G005082P08LogH6 := by
  have hBridge1 : q11EdgeS000G005082P08LogY = N3.frac (-182175591513) (917336036263) := rfl
  have hInt2 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182175591513 : Int) * (-182175591513 : Int) * (841505403426712051005169 : Int) = (33187946143111437629169 : Int) * 917336036263 * 917336036263 := rfl
  have hBridge6 : (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) = N3.frac (33187946143111437629169) (841505403426712051005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P08LogY ^ 2) = (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) := pow_two q11EdgeS000G005082P08LogY
  have hBridge8 : (q11EdgeS000G005082P08LogY ^ 2) = N3.frac (33187946143111437629169) (841505403426712051005169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G005082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G005082P08LogH5_exact : hsum (q11EdgeS000G005082P08LogY ^ 2) 5 1 = q11EdgeS000G005082P08LogH5 := by
  have hBridge1 : q11EdgeS000G005082P08LogY = N3.frac (-182175591513) (917336036263) := rfl
  have hInt2 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182175591513 : Int) * (-182175591513 : Int) * (841505403426712051005169 : Int) = (33187946143111437629169 : Int) * 917336036263 * 917336036263 := rfl
  have hBridge6 : (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) = N3.frac (33187946143111437629169) (841505403426712051005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P08LogY ^ 2) = (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) := pow_two q11EdgeS000G005082P08LogY
  have hBridge8 : (q11EdgeS000G005082P08LogY ^ 2) = N3.frac (33187946143111437629169) (841505403426712051005169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33187946143111437629169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 841505403426712051005169 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G005082P08LogY ^ 2) * q11EdgeS000G005082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082P08LogY ^ 2) * q11EdgeS000G005082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082P08LogY ^ 2) * q11EdgeS000G005082P08LogH6)) = q11EdgeS000G005082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P08LogY ^ 2) 5 0 q11EdgeS000G005082P08LogH6 q11EdgeS000G005082P08LogH5 q11EdgeS000G005082P08LogH6_exact hBridge32
theorem q11EdgeS000G005082P08LogH4_exact : hsum (q11EdgeS000G005082P08LogY ^ 2) 4 2 = q11EdgeS000G005082P08LogH4 := by
  have hBridge1 : q11EdgeS000G005082P08LogY = N3.frac (-182175591513) (917336036263) := rfl
  have hInt2 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182175591513 : Int) * (-182175591513 : Int) * (841505403426712051005169 : Int) = (33187946143111437629169 : Int) * 917336036263 * 917336036263 := rfl
  have hBridge6 : (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) = N3.frac (33187946143111437629169) (841505403426712051005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P08LogY ^ 2) = (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) := pow_two q11EdgeS000G005082P08LogY
  have hBridge8 : (q11EdgeS000G005082P08LogY ^ 2) = N3.frac (33187946143111437629169) (841505403426712051005169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P08LogH4 = N3.frac (9555250952981835499719380) (83309034939244493049511731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9256559437693832561056859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33187946143111437629169 : Int) * (1 : Int) * (9256559437693832561056859 : Int) = (33187946143111437629169 : Int) * 841505403426712051005169 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G005082P08LogY ^ 2) * q11EdgeS000G005082P08LogH5) = N3.frac (33187946143111437629169) (9256559437693832561056859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9256559437693832561056859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83309034939244493049511731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9256559437693832561056859 + (33187946143111437629169 : Int) * 9) * (83309034939244493049511731 : Int) = (9555250952981835499719380 : Int) * 9 * 9256559437693832561056859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082P08LogY ^ 2) * q11EdgeS000G005082P08LogH5)) = N3.frac (9555250952981835499719380) (83309034939244493049511731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83309034939244493049511731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83309034939244493049511731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9555250952981835499719380 : Int) * 83309034939244493049511731 = (9555250952981835499719380 : Int) * 83309034939244493049511731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082P08LogY ^ 2) * q11EdgeS000G005082P08LogH5)) = q11EdgeS000G005082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P08LogY ^ 2) 4 1 q11EdgeS000G005082P08LogH5 q11EdgeS000G005082P08LogH4 q11EdgeS000G005082P08LogH5_exact hBridge32
theorem q11EdgeS000G005082P08LogH3_exact : hsum (q11EdgeS000G005082P08LogY ^ 2) 3 3 = q11EdgeS000G005082P08LogH3 := by
  have hBridge1 : q11EdgeS000G005082P08LogY = N3.frac (-182175591513) (917336036263) := rfl
  have hInt2 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182175591513 : Int) * (-182175591513 : Int) * (841505403426712051005169 : Int) = (33187946143111437629169 : Int) * 917336036263 * 917336036263 := rfl
  have hBridge6 : (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) = N3.frac (33187946143111437629169) (841505403426712051005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P08LogY ^ 2) = (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) := pow_two q11EdgeS000G005082P08LogY
  have hBridge8 : (q11EdgeS000G005082P08LogY ^ 2) = N3.frac (33187946143111437629169) (841505403426712051005169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P08LogH3 = N3.frac (8036093014857701619965153595604875251627469478231) (54526113487719211959713843776352400164111383329197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P08LogH4 = N3.frac (9555250952981835499719380) (83309034939244493049511731) := rfl
  have hInt19 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83309034939244493049511731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7789444783959887422816263396621771452015911904171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33187946143111437629169 : Int) * (9555250952981835499719380 : Int) * (7789444783959887422816263396621771452015911904171 : Int) = (35235461556830599592698599854729114230222510580 : Int) * 841505403426712051005169 * 83309034939244493049511731 := rfl
  have hBridge23 : ((q11EdgeS000G005082P08LogY ^ 2) * q11EdgeS000G005082P08LogH4) = N3.frac (35235461556830599592698599854729114230222510580) (7789444783959887422816263396621771452015911904171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7789444783959887422816263396621771452015911904171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54526113487719211959713843776352400164111383329197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7789444783959887422816263396621771452015911904171 + (35235461556830599592698599854729114230222510580 : Int) * 7) * (54526113487719211959713843776352400164111383329197 : Int) = (8036093014857701619965153595604875251627469478231 : Int) * 7 * 7789444783959887422816263396621771452015911904171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082P08LogY ^ 2) * q11EdgeS000G005082P08LogH4)) = N3.frac (8036093014857701619965153595604875251627469478231) (54526113487719211959713843776352400164111383329197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54526113487719211959713843776352400164111383329197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54526113487719211959713843776352400164111383329197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8036093014857701619965153595604875251627469478231 : Int) * 54526113487719211959713843776352400164111383329197 = (8036093014857701619965153595604875251627469478231 : Int) * 54526113487719211959713843776352400164111383329197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082P08LogY ^ 2) * q11EdgeS000G005082P08LogH4)) = q11EdgeS000G005082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P08LogY ^ 2) 3 2 q11EdgeS000G005082P08LogH4 q11EdgeS000G005082P08LogH3 q11EdgeS000G005082P08LogH4_exact hBridge32
theorem q11EdgeS000G005082P08LogH2_exact : hsum (q11EdgeS000G005082P08LogY ^ 2) 2 4 = q11EdgeS000G005082P08LogH2 := by
  have hBridge1 : q11EdgeS000G005082P08LogY = N3.frac (-182175591513) (917336036263) := rfl
  have hInt2 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182175591513 : Int) * (-182175591513 : Int) * (841505403426712051005169 : Int) = (33187946143111437629169 : Int) * 917336036263 * 917336036263 := rfl
  have hBridge6 : (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) = N3.frac (33187946143111437629169) (841505403426712051005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P08LogY ^ 2) = (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) := pow_two q11EdgeS000G005082P08LogY
  have hBridge8 : (q11EdgeS000G005082P08LogY ^ 2) = N3.frac (33187946143111437629169) (841505403426712051005169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P08LogH2 = N3.frac (47217526238664497847314314973890146271200170462701304212790561653956219488) (229420095638869203653433457998748563138192472983020368403440758967378096465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P08LogH3 = N3.frac (8036093014857701619965153595604875251627469478231) (54526113487719211959713843776352400164111383329197) := rfl
  have hInt19 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54526113487719211959713843776352400164111383329197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45884019127773840730686691599749712627638494596604073680688151793475619293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33187946143111437629169 : Int) * (8036093014857701619965153595604875251627469478231 : Int) * (45884019127773840730686691599749712627638494596604073680688151793475619293 : Int) = (266701422178131423325524674828086728712335173219446106420481972096120039 : Int) * 841505403426712051005169 * 54526113487719211959713843776352400164111383329197 := rfl
  have hBridge23 : ((q11EdgeS000G005082P08LogY ^ 2) * q11EdgeS000G005082P08LogH3) = N3.frac (266701422178131423325524674828086728712335173219446106420481972096120039) (45884019127773840730686691599749712627638494596604073680688151793475619293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45884019127773840730686691599749712627638494596604073680688151793475619293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (229420095638869203653433457998748563138192472983020368403440758967378096465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45884019127773840730686691599749712627638494596604073680688151793475619293 + (266701422178131423325524674828086728712335173219446106420481972096120039 : Int) * 5) * (229420095638869203653433457998748563138192472983020368403440758967378096465 : Int) = (47217526238664497847314314973890146271200170462701304212790561653956219488 : Int) * 5 * 45884019127773840730686691599749712627638494596604073680688151793475619293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082P08LogY ^ 2) * q11EdgeS000G005082P08LogH3)) = N3.frac (47217526238664497847314314973890146271200170462701304212790561653956219488) (229420095638869203653433457998748563138192472983020368403440758967378096465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (229420095638869203653433457998748563138192472983020368403440758967378096465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (229420095638869203653433457998748563138192472983020368403440758967378096465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47217526238664497847314314973890146271200170462701304212790561653956219488 : Int) * 229420095638869203653433457998748563138192472983020368403440758967378096465 = (47217526238664497847314314973890146271200170462701304212790561653956219488 : Int) * 229420095638869203653433457998748563138192472983020368403440758967378096465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082P08LogY ^ 2) * q11EdgeS000G005082P08LogH3)) = q11EdgeS000G005082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P08LogY ^ 2) 2 3 q11EdgeS000G005082P08LogH3 q11EdgeS000G005082P08LogH2 q11EdgeS000G005082P08LogH3_exact hBridge32
theorem q11EdgeS000G005082P08LogH1_exact : hsum (q11EdgeS000G005082P08LogY ^ 2) 1 5 = q11EdgeS000G005082P08LogH1 := by
  have hBridge1 : q11EdgeS000G005082P08LogY = N3.frac (-182175591513) (917336036263) := rfl
  have hInt2 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182175591513 : Int) * (-182175591513 : Int) * (841505403426712051005169 : Int) = (33187946143111437629169 : Int) * 917336036263 * 917336036263 := rfl
  have hBridge6 : (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) = N3.frac (33187946143111437629169) (841505403426712051005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P08LogY ^ 2) = (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) := pow_two q11EdgeS000G005082P08LogY
  have hBridge8 : (q11EdgeS000G005082P08LogY ^ 2) = N3.frac (33187946143111437629169) (841505403426712051005169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P08LogH1 = N3.frac (197759408288240736820481706325713039798813441513517995514385541731511695801368298830977571840764001) (579174750404344473709606500278913246262885662070619415518261726791579208758189905939475131286882755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P08LogH2 = N3.frac (47217526238664497847314314973890146271200170462701304212790561653956219488) (229420095638869203653433457998748563138192472983020368403440758967378096465) := rfl
  have hInt19 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (229420095638869203653433457998748563138192472983020368403440758967378096465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193058250134781491236535500092971082087628554023539805172753908930526402919396635313158377095627585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33187946143111437629169 : Int) * (47217526238664497847314314973890146271200170462701304212790561653956219488 : Int) * (193058250134781491236535500092971082087628554023539805172753908930526402919396635313158377095627585 : Int) = (1567052717819748527982068744247319237061629163326063447210544266995097627323887839273064915045472 : Int) * 841505403426712051005169 * 229420095638869203653433457998748563138192472983020368403440758967378096465 := rfl
  have hBridge23 : ((q11EdgeS000G005082P08LogY ^ 2) * q11EdgeS000G005082P08LogH2) = N3.frac (1567052717819748527982068744247319237061629163326063447210544266995097627323887839273064915045472) (193058250134781491236535500092971082087628554023539805172753908930526402919396635313158377095627585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193058250134781491236535500092971082087628554023539805172753908930526402919396635313158377095627585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (579174750404344473709606500278913246262885662070619415518261726791579208758189905939475131286882755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 193058250134781491236535500092971082087628554023539805172753908930526402919396635313158377095627585 + (1567052717819748527982068744247319237061629163326063447210544266995097627323887839273064915045472 : Int) * 3) * (579174750404344473709606500278913246262885662070619415518261726791579208758189905939475131286882755 : Int) = (197759408288240736820481706325713039798813441513517995514385541731511695801368298830977571840764001 : Int) * 3 * 193058250134781491236535500092971082087628554023539805172753908930526402919396635313158377095627585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082P08LogY ^ 2) * q11EdgeS000G005082P08LogH2)) = N3.frac (197759408288240736820481706325713039798813441513517995514385541731511695801368298830977571840764001) (579174750404344473709606500278913246262885662070619415518261726791579208758189905939475131286882755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (579174750404344473709606500278913246262885662070619415518261726791579208758189905939475131286882755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (579174750404344473709606500278913246262885662070619415518261726791579208758189905939475131286882755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197759408288240736820481706325713039798813441513517995514385541731511695801368298830977571840764001 : Int) * 579174750404344473709606500278913246262885662070619415518261726791579208758189905939475131286882755 = (197759408288240736820481706325713039798813441513517995514385541731511695801368298830977571840764001 : Int) * 579174750404344473709606500278913246262885662070619415518261726791579208758189905939475131286882755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082P08LogY ^ 2) * q11EdgeS000G005082P08LogH2)) = q11EdgeS000G005082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P08LogY ^ 2) 1 4 q11EdgeS000G005082P08LogH2 q11EdgeS000G005082P08LogH1 q11EdgeS000G005082P08LogH2_exact hBridge32
theorem q11EdgeS000G005082P08LogH0_exact : hsum (q11EdgeS000G005082P08LogY ^ 2) 0 6 = q11EdgeS000G005082P08LogH0 := by
  have hBridge1 : q11EdgeS000G005082P08LogY = N3.frac (-182175591513) (917336036263) := rfl
  have hInt2 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182175591513 : Int) * (-182175591513 : Int) * (841505403426712051005169 : Int) = (33187946143111437629169 : Int) * 917336036263 * 917336036263 := rfl
  have hBridge6 : (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) = N3.frac (33187946143111437629169) (841505403426712051005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P08LogY ^ 2) = (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) := pow_two q11EdgeS000G005082P08LogY
  have hBridge8 : (q11EdgeS000G005082P08LogY ^ 2) = N3.frac (33187946143111437629169) (841505403426712051005169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P08LogH0 = N3.frac (164647303528378958056230758908585345121823083863672619292717800305297836550988938871302892477369296003589388998221161568588) (162459560664524384978423328986869442806679980789168044775299687295561826741777344970693388234349260039582140578734133986865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P08LogH1 = N3.frac (197759408288240736820481706325713039798813441513517995514385541731511695801368298830977571840764001) (579174750404344473709606500278913246262885662070619415518261726791579208758189905939475131286882755) := rfl
  have hInt19 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (579174750404344473709606500278913246262885662070619415518261726791579208758189905939475131286882755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (162459560664524384978423328986869442806679980789168044775299687295561826741777344970693388234349260039582140578734133986865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33187946143111437629169 : Int) * (197759408288240736820481706325713039798813441513517995514385541731511695801368298830977571840764001 : Int) * (162459560664524384978423328986869442806679980789168044775299687295561826741777344970693388234349260039582140578734133986865 : Int) = (2187742863854573077807429921715902315143103074504574517418113009736009809211593900609504243020035964007248419487027581723 : Int) * 841505403426712051005169 * 579174750404344473709606500278913246262885662070619415518261726791579208758189905939475131286882755 := rfl
  have hBridge23 : ((q11EdgeS000G005082P08LogY ^ 2) * q11EdgeS000G005082P08LogH1) = N3.frac (2187742863854573077807429921715902315143103074504574517418113009736009809211593900609504243020035964007248419487027581723) (162459560664524384978423328986869442806679980789168044775299687295561826741777344970693388234349260039582140578734133986865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162459560664524384978423328986869442806679980789168044775299687295561826741777344970693388234349260039582140578734133986865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162459560664524384978423328986869442806679980789168044775299687295561826741777344970693388234349260039582140578734133986865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 162459560664524384978423328986869442806679980789168044775299687295561826741777344970693388234349260039582140578734133986865 + (2187742863854573077807429921715902315143103074504574517418113009736009809211593900609504243020035964007248419487027581723 : Int) * 1) * (162459560664524384978423328986869442806679980789168044775299687295561826741777344970693388234349260039582140578734133986865 : Int) = (164647303528378958056230758908585345121823083863672619292717800305297836550988938871302892477369296003589388998221161568588 : Int) * 1 * 162459560664524384978423328986869442806679980789168044775299687295561826741777344970693388234349260039582140578734133986865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082P08LogY ^ 2) * q11EdgeS000G005082P08LogH1)) = N3.frac (164647303528378958056230758908585345121823083863672619292717800305297836550988938871302892477369296003589388998221161568588) (162459560664524384978423328986869442806679980789168044775299687295561826741777344970693388234349260039582140578734133986865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162459560664524384978423328986869442806679980789168044775299687295561826741777344970693388234349260039582140578734133986865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162459560664524384978423328986869442806679980789168044775299687295561826741777344970693388234349260039582140578734133986865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164647303528378958056230758908585345121823083863672619292717800305297836550988938871302892477369296003589388998221161568588 : Int) * 162459560664524384978423328986869442806679980789168044775299687295561826741777344970693388234349260039582140578734133986865 = (164647303528378958056230758908585345121823083863672619292717800305297836550988938871302892477369296003589388998221161568588 : Int) * 162459560664524384978423328986869442806679980789168044775299687295561826741777344970693388234349260039582140578734133986865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082P08LogY ^ 2) * q11EdgeS000G005082P08LogH1)) = q11EdgeS000G005082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P08LogY ^ 2) 0 5 q11EdgeS000G005082P08LogH1 q11EdgeS000G005082P08LogH0 q11EdgeS000G005082P08LogH1_exact hBridge32
theorem q11EdgeS000G005082P08LogP0_exact : (q11EdgeS000G005082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G005082P08LogP0 := by
  have hBridge1 : q11EdgeS000G005082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G005082P08LogP1_exact : (q11EdgeS000G005082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G005082P08LogP1 := by
  have hBridge1 : q11EdgeS000G005082P08LogP1 = N3.frac (33187946143111437629169) (841505403426712051005169) := rfl
  have hBridge2 : q11EdgeS000G005082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082P08LogY = N3.frac (-182175591513) (917336036263) := rfl
  have hInt4 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182175591513 : Int) * (-182175591513 : Int) * (841505403426712051005169 : Int) = (33187946143111437629169 : Int) * 917336036263 * 917336036263 := rfl
  have hBridge8 : (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) = N3.frac (33187946143111437629169) (841505403426712051005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P08LogY ^ 2) = (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) := pow_two q11EdgeS000G005082P08LogY
  have hBridge10 : (q11EdgeS000G005082P08LogY ^ 2) = N3.frac (33187946143111437629169) (841505403426712051005169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33187946143111437629169 : Int) * (841505403426712051005169 : Int) = (33187946143111437629169 : Int) * 1 * 841505403426712051005169 := rfl
  have hBridge15 : (q11EdgeS000G005082P08LogP0 * (q11EdgeS000G005082P08LogY ^ 2)) = N3.frac (33187946143111437629169) (841505403426712051005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33187946143111437629169 : Int) * 841505403426712051005169 = (33187946143111437629169 : Int) * 841505403426712051005169 := rfl
  have hBridge19 : (q11EdgeS000G005082P08LogP0 * (q11EdgeS000G005082P08LogY ^ 2)) = q11EdgeS000G005082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P08LogY ^ 2) 0 q11EdgeS000G005082P08LogP0 q11EdgeS000G005082P08LogP1 q11EdgeS000G005082P08LogP0_exact hBridge19
theorem q11EdgeS000G005082P08LogP2_exact : (q11EdgeS000G005082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G005082P08LogP2 := by
  have hBridge1 : q11EdgeS000G005082P08LogP2 = N3.frac (1101439769198065348519341174035528807559630561) (708131343996353402074205763329251950183264718561) := rfl
  have hBridge2 : q11EdgeS000G005082P08LogP1 = N3.frac (33187946143111437629169) (841505403426712051005169) := rfl
  have hBridge3 : q11EdgeS000G005082P08LogY = N3.frac (-182175591513) (917336036263) := rfl
  have hInt4 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182175591513 : Int) * (-182175591513 : Int) * (841505403426712051005169 : Int) = (33187946143111437629169 : Int) * 917336036263 * 917336036263 := rfl
  have hBridge8 : (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) = N3.frac (33187946143111437629169) (841505403426712051005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P08LogY ^ 2) = (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) := pow_two q11EdgeS000G005082P08LogY
  have hBridge10 : (q11EdgeS000G005082P08LogY ^ 2) = N3.frac (33187946143111437629169) (841505403426712051005169) := hBridge9.trans hBridge8
  have hInt11 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (708131343996353402074205763329251950183264718561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33187946143111437629169 : Int) * (33187946143111437629169 : Int) * (708131343996353402074205763329251950183264718561 : Int) = (1101439769198065348519341174035528807559630561 : Int) * 841505403426712051005169 * 841505403426712051005169 := rfl
  have hBridge15 : (q11EdgeS000G005082P08LogP1 * (q11EdgeS000G005082P08LogY ^ 2)) = N3.frac (1101439769198065348519341174035528807559630561) (708131343996353402074205763329251950183264718561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (708131343996353402074205763329251950183264718561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (708131343996353402074205763329251950183264718561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1101439769198065348519341174035528807559630561 : Int) * 708131343996353402074205763329251950183264718561 = (1101439769198065348519341174035528807559630561 : Int) * 708131343996353402074205763329251950183264718561 := rfl
  have hBridge19 : (q11EdgeS000G005082P08LogP1 * (q11EdgeS000G005082P08LogY ^ 2)) = q11EdgeS000G005082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P08LogY ^ 2) 1 q11EdgeS000G005082P08LogP1 q11EdgeS000G005082P08LogP2 q11EdgeS000G005082P08LogP1_exact hBridge19
theorem q11EdgeS000G005082P08LogP3_exact : (q11EdgeS000G005082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G005082P08LogP3 := by
  have hBridge1 : q11EdgeS000G005082P08LogP3 = N3.frac (36554523740026484923006302632554047118790394669932523097311357433809) (595896352308751178320606384412333930229071358397455502346599373941241809) := rfl
  have hBridge2 : q11EdgeS000G005082P08LogP2 = N3.frac (1101439769198065348519341174035528807559630561) (708131343996353402074205763329251950183264718561) := rfl
  have hBridge3 : q11EdgeS000G005082P08LogY = N3.frac (-182175591513) (917336036263) := rfl
  have hInt4 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182175591513 : Int) * (-182175591513 : Int) * (841505403426712051005169 : Int) = (33187946143111437629169 : Int) * 917336036263 * 917336036263 := rfl
  have hBridge8 : (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) = N3.frac (33187946143111437629169) (841505403426712051005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P08LogY ^ 2) = (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) := pow_two q11EdgeS000G005082P08LogY
  have hBridge10 : (q11EdgeS000G005082P08LogY ^ 2) = N3.frac (33187946143111437629169) (841505403426712051005169) := hBridge9.trans hBridge8
  have hInt11 : (708131343996353402074205763329251950183264718561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595896352308751178320606384412333930229071358397455502346599373941241809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1101439769198065348519341174035528807559630561 : Int) * (33187946143111437629169 : Int) * (595896352308751178320606384412333930229071358397455502346599373941241809 : Int) = (36554523740026484923006302632554047118790394669932523097311357433809 : Int) * 708131343996353402074205763329251950183264718561 * 841505403426712051005169 := rfl
  have hBridge15 : (q11EdgeS000G005082P08LogP2 * (q11EdgeS000G005082P08LogY ^ 2)) = N3.frac (36554523740026484923006302632554047118790394669932523097311357433809) (595896352308751178320606384412333930229071358397455502346599373941241809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595896352308751178320606384412333930229071358397455502346599373941241809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595896352308751178320606384412333930229071358397455502346599373941241809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36554523740026484923006302632554047118790394669932523097311357433809 : Int) * 595896352308751178320606384412333930229071358397455502346599373941241809 = (36554523740026484923006302632554047118790394669932523097311357433809 : Int) * 595896352308751178320606384412333930229071358397455502346599373941241809 := rfl
  have hBridge19 : (q11EdgeS000G005082P08LogP2 * (q11EdgeS000G005082P08LogY ^ 2)) = q11EdgeS000G005082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P08LogY ^ 2) 2 q11EdgeS000G005082P08LogP2 q11EdgeS000G005082P08LogP3 q11EdgeS000G005082P08LogP2_exact hBridge19
theorem q11EdgeS000G005082P08LogP4_exact : (q11EdgeS000G005082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G005082P08LogP4 := by
  have hBridge1 : q11EdgeS000G005082P08LogP4 = N3.frac (1213169565171087464479325151807851380184516287981608754890739973278646489699327818805174721) (501450000350081795419572727514210602825009231229973519929230932287081566024406844969242537910721) := rfl
  have hBridge2 : q11EdgeS000G005082P08LogP3 = N3.frac (36554523740026484923006302632554047118790394669932523097311357433809) (595896352308751178320606384412333930229071358397455502346599373941241809) := rfl
  have hBridge3 : q11EdgeS000G005082P08LogY = N3.frac (-182175591513) (917336036263) := rfl
  have hInt4 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182175591513 : Int) * (-182175591513 : Int) * (841505403426712051005169 : Int) = (33187946143111437629169 : Int) * 917336036263 * 917336036263 := rfl
  have hBridge8 : (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) = N3.frac (33187946143111437629169) (841505403426712051005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P08LogY ^ 2) = (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) := pow_two q11EdgeS000G005082P08LogY
  have hBridge10 : (q11EdgeS000G005082P08LogY ^ 2) = N3.frac (33187946143111437629169) (841505403426712051005169) := hBridge9.trans hBridge8
  have hInt11 : (595896352308751178320606384412333930229071358397455502346599373941241809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (501450000350081795419572727514210602825009231229973519929230932287081566024406844969242537910721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36554523740026484923006302632554047118790394669932523097311357433809 : Int) * (33187946143111437629169 : Int) * (501450000350081795419572727514210602825009231229973519929230932287081566024406844969242537910721 : Int) = (1213169565171087464479325151807851380184516287981608754890739973278646489699327818805174721 : Int) * 595896352308751178320606384412333930229071358397455502346599373941241809 * 841505403426712051005169 := rfl
  have hBridge15 : (q11EdgeS000G005082P08LogP3 * (q11EdgeS000G005082P08LogY ^ 2)) = N3.frac (1213169565171087464479325151807851380184516287981608754890739973278646489699327818805174721) (501450000350081795419572727514210602825009231229973519929230932287081566024406844969242537910721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (501450000350081795419572727514210602825009231229973519929230932287081566024406844969242537910721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (501450000350081795419572727514210602825009231229973519929230932287081566024406844969242537910721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1213169565171087464479325151807851380184516287981608754890739973278646489699327818805174721 : Int) * 501450000350081795419572727514210602825009231229973519929230932287081566024406844969242537910721 = (1213169565171087464479325151807851380184516287981608754890739973278646489699327818805174721 : Int) * 501450000350081795419572727514210602825009231229973519929230932287081566024406844969242537910721 := rfl
  have hBridge19 : (q11EdgeS000G005082P08LogP3 * (q11EdgeS000G005082P08LogY ^ 2)) = q11EdgeS000G005082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P08LogY ^ 2) 3 q11EdgeS000G005082P08LogP3 q11EdgeS000G005082P08LogP4 q11EdgeS000G005082P08LogP3_exact hBridge19
theorem q11EdgeS000G005082P08LogP5_exact : (q11EdgeS000G005082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G005082P08LogP5 := by
  have hBridge1 : q11EdgeS000G005082P08LogP5 = N3.frac (40262606191359972092004921298091382186046481940087576492706901010508536928331526690433158522033627788217051036849) (421972884842920480463437218147712838458909041010826090325453733235225524004616480443359449959348727375538027477231516849) := rfl
  have hBridge2 : q11EdgeS000G005082P08LogP4 = N3.frac (1213169565171087464479325151807851380184516287981608754890739973278646489699327818805174721) (501450000350081795419572727514210602825009231229973519929230932287081566024406844969242537910721) := rfl
  have hBridge3 : q11EdgeS000G005082P08LogY = N3.frac (-182175591513) (917336036263) := rfl
  have hInt4 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182175591513 : Int) * (-182175591513 : Int) * (841505403426712051005169 : Int) = (33187946143111437629169 : Int) * 917336036263 * 917336036263 := rfl
  have hBridge8 : (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) = N3.frac (33187946143111437629169) (841505403426712051005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P08LogY ^ 2) = (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) := pow_two q11EdgeS000G005082P08LogY
  have hBridge10 : (q11EdgeS000G005082P08LogY ^ 2) = N3.frac (33187946143111437629169) (841505403426712051005169) := hBridge9.trans hBridge8
  have hInt11 : (501450000350081795419572727514210602825009231229973519929230932287081566024406844969242537910721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421972884842920480463437218147712838458909041010826090325453733235225524004616480443359449959348727375538027477231516849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1213169565171087464479325151807851380184516287981608754890739973278646489699327818805174721 : Int) * (33187946143111437629169 : Int) * (421972884842920480463437218147712838458909041010826090325453733235225524004616480443359449959348727375538027477231516849 : Int) = (40262606191359972092004921298091382186046481940087576492706901010508536928331526690433158522033627788217051036849 : Int) * 501450000350081795419572727514210602825009231229973519929230932287081566024406844969242537910721 * 841505403426712051005169 := rfl
  have hBridge15 : (q11EdgeS000G005082P08LogP4 * (q11EdgeS000G005082P08LogY ^ 2)) = N3.frac (40262606191359972092004921298091382186046481940087576492706901010508536928331526690433158522033627788217051036849) (421972884842920480463437218147712838458909041010826090325453733235225524004616480443359449959348727375538027477231516849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421972884842920480463437218147712838458909041010826090325453733235225524004616480443359449959348727375538027477231516849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (421972884842920480463437218147712838458909041010826090325453733235225524004616480443359449959348727375538027477231516849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40262606191359972092004921298091382186046481940087576492706901010508536928331526690433158522033627788217051036849 : Int) * 421972884842920480463437218147712838458909041010826090325453733235225524004616480443359449959348727375538027477231516849 = (40262606191359972092004921298091382186046481940087576492706901010508536928331526690433158522033627788217051036849 : Int) * 421972884842920480463437218147712838458909041010826090325453733235225524004616480443359449959348727375538027477231516849 := rfl
  have hBridge19 : (q11EdgeS000G005082P08LogP4 * (q11EdgeS000G005082P08LogY ^ 2)) = q11EdgeS000G005082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P08LogY ^ 2) 4 q11EdgeS000G005082P08LogP4 q11EdgeS000G005082P08LogP5 q11EdgeS000G005082P08LogP4_exact hBridge19
theorem q11EdgeS000G005082P08LogP6_exact : (q11EdgeS000G005082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G005082P08LogP6 := by
  have hBridge1 : q11EdgeS000G005082P08LogP6 = N3.frac (1336233205860159875093572624953789474252279986277771941763985998045767793887009600361390849371853634049615475334438025824534125816248481) (355092462694875305769228951912801787484698624734597020276402159984033528448693184378583325183867247257486547233548333415427007567507657009592481) := rfl
  have hBridge2 : q11EdgeS000G005082P08LogP5 = N3.frac (40262606191359972092004921298091382186046481940087576492706901010508536928331526690433158522033627788217051036849) (421972884842920480463437218147712838458909041010826090325453733235225524004616480443359449959348727375538027477231516849) := rfl
  have hBridge3 : q11EdgeS000G005082P08LogY = N3.frac (-182175591513) (917336036263) := rfl
  have hInt4 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182175591513 : Int) * (-182175591513 : Int) * (841505403426712051005169 : Int) = (33187946143111437629169 : Int) * 917336036263 * 917336036263 := rfl
  have hBridge8 : (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) = N3.frac (33187946143111437629169) (841505403426712051005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P08LogY ^ 2) = (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) := pow_two q11EdgeS000G005082P08LogY
  have hBridge10 : (q11EdgeS000G005082P08LogY ^ 2) = N3.frac (33187946143111437629169) (841505403426712051005169) := hBridge9.trans hBridge8
  have hInt11 : (421972884842920480463437218147712838458909041010826090325453733235225524004616480443359449959348727375538027477231516849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (355092462694875305769228951912801787484698624734597020276402159984033528448693184378583325183867247257486547233548333415427007567507657009592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40262606191359972092004921298091382186046481940087576492706901010508536928331526690433158522033627788217051036849 : Int) * (33187946143111437629169 : Int) * (355092462694875305769228951912801787484698624734597020276402159984033528448693184378583325183867247257486547233548333415427007567507657009592481 : Int) = (1336233205860159875093572624953789474252279986277771941763985998045767793887009600361390849371853634049615475334438025824534125816248481 : Int) * 421972884842920480463437218147712838458909041010826090325453733235225524004616480443359449959348727375538027477231516849 * 841505403426712051005169 := rfl
  have hBridge15 : (q11EdgeS000G005082P08LogP5 * (q11EdgeS000G005082P08LogY ^ 2)) = N3.frac (1336233205860159875093572624953789474252279986277771941763985998045767793887009600361390849371853634049615475334438025824534125816248481) (355092462694875305769228951912801787484698624734597020276402159984033528448693184378583325183867247257486547233548333415427007567507657009592481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (355092462694875305769228951912801787484698624734597020276402159984033528448693184378583325183867247257486547233548333415427007567507657009592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (355092462694875305769228951912801787484698624734597020276402159984033528448693184378583325183867247257486547233548333415427007567507657009592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1336233205860159875093572624953789474252279986277771941763985998045767793887009600361390849371853634049615475334438025824534125816248481 : Int) * 355092462694875305769228951912801787484698624734597020276402159984033528448693184378583325183867247257486547233548333415427007567507657009592481 = (1336233205860159875093572624953789474252279986277771941763985998045767793887009600361390849371853634049615475334438025824534125816248481 : Int) * 355092462694875305769228951912801787484698624734597020276402159984033528448693184378583325183867247257486547233548333415427007567507657009592481 := rfl
  have hBridge19 : (q11EdgeS000G005082P08LogP5 * (q11EdgeS000G005082P08LogY ^ 2)) = q11EdgeS000G005082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P08LogY ^ 2) 5 q11EdgeS000G005082P08LogP5 q11EdgeS000G005082P08LogP6 q11EdgeS000G005082P08LogP5_exact hBridge19
def q11EdgeS000G005082P08LogPositive : QI := ⟨((319534089283 : Rat) / 1099511627776), ((319534092707 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G005082P08LogPositive_exact : logPos q11EdgeS000G005082P08LogArgument q11EdgeS000G005082P08LogK = q11EdgeS000G005082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G005082P08LogArgument q11EdgeS000G005082P08LogK q11EdgeS000G005082P08LogDown q11EdgeS000G005082P08LogUp q11EdgeS000G005082P08LogY q11EdgeS000G005082P08LogH0 q11EdgeS000G005082P08LogP6 q11EdgeS000G005082P08LogPositive
    q11EdgeS000G005082P08LogDown_exact q11EdgeS000G005082P08LogUp_exact q11EdgeS000G005082P08LogY_exact q11EdgeS000G005082P08LogH0_exact q11EdgeS000G005082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P08LogDown = N3.frac (367580222375) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G005082P08LogUp = N3.frac (735160444751) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G005082P08LogY = N3.frac (-182175591513) (917336036263) := rfl
  have hBridge7 : q11EdgeS000G005082P08LogH0 = N3.frac (164647303528378958056230758908585345121823083863672619292717800305297836550988938871302892477369296003589388998221161568588) (162459560664524384978423328986869442806679980789168044775299687295561826741777344970693388234349260039582140578734133986865) := rfl
  have hBridge8 : q11EdgeS000G005082P08LogP6 = N3.frac (1336233205860159875093572624953789474252279986277771941763985998045767793887009600361390849371853634049615475334438025824534125816248481) (355092462694875305769228951912801787484698624734597020276402159984033528448693184378583325183867247257486547233548333415427007567507657009592481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367580222375 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367580222374 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G005082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (917336036263 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917336036262 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182175591513 : Int) * 1 < (0 : Int) * 917336036263 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182175591512 rfl
  have hBridge16 : q11EdgeS000G005082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G005082P08LogY) = N3.frac (182175591513) (917336036263) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182175591513) (917336036263))
  have hInt18 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (162459560664524384978423328986869442806679980789168044775299687295561826741777344970693388234349260039582140578734133986865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (149030009433023189596214715392064046237355191355848400879595121631654064294953585663107850661599350349877339325300819341610692405685495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182175591513 : Int) * (164647303528378958056230758908585345121823083863672619292717800305297836550988938871302892477369296003589388998221161568588 : Int) * (149030009433023189596214715392064046237355191355848400879595121631654064294953585663107850661599350349877339325300819341610692405685495 : Int) = (-29994719911302888665916455219396429541611369347802364872232920964001845361315601723999803018052589465598283911921194613551461820193644 : Int) * 917336036263 * 162459560664524384978423328986869442806679980789168044775299687295561826741777344970693388234349260039582140578734133986865 := rfl
  have hBridge22 : (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogH0) = N3.frac (-29994719911302888665916455219396429541611369347802364872232920964001845361315601723999803018052589465598283911921194613551461820193644) (149030009433023189596214715392064046237355191355848400879595121631654064294953585663107850661599350349877339325300819341610692405685495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (149030009433023189596214715392064046237355191355848400879595121631654064294953585663107850661599350349877339325300819341610692405685495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149030009433023189596214715392064046237355191355848400879595121631654064294953585663107850661599350349877339325300819341610692405685495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-29994719911302888665916455219396429541611369347802364872232920964001845361315601723999803018052589465598283911921194613551461820193644 : Int) * (149030009433023189596214715392064046237355191355848400879595121631654064294953585663107850661599350349877339325300819341610692405685495 : Int) = (-59989439822605777331832910438792859083222738695604729744465841928003690722631203447999606036105178931196567823842389227102923640387288 : Int) * 1 * 149030009433023189596214715392064046237355191355848400879595121631654064294953585663107850661599350349877339325300819341610692405685495 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogH0)) = N3.frac (-59989439822605777331832910438792859083222738695604729744465841928003690722631203447999606036105178931196567823842389227102923640387288) (149030009433023189596214715392064046237355191355848400879595121631654064294953585663107850661599350349877339325300819341610692405685495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (355092462694875305769228951912801787484698624734597020276402159984033528448693184378583325183867247257486547233548333415427007567507657009592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325739112235384108197384622941431423737994717177162520942965398114284908354018253120073058311435166272771666591268956312137364057576779471081694289468138503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182175591513 : Int) * (1336233205860159875093572624953789474252279986277771941763985998045767793887009600361390849371853634049615475334438025824534125816248481 : Int) * (325739112235384108197384622941431423737994717177162520942965398114284908354018253120073058311435166272771666591268956312137364057576779471081694289468138503 : Int) = (243429074676886923205919789175380701762782389889044626614568737834637409897611039432546116551702920276247336809249908854024473918229430972762741753 : Int) * 917336036263 * 355092462694875305769228951912801787484698624734597020276402159984033528448693184378583325183867247257486547233548333415427007567507657009592481 := rfl
  have hBridge32 : ((-q11EdgeS000G005082P08LogY) * q11EdgeS000G005082P08LogP6) = N3.frac (243429074676886923205919789175380701762782389889044626614568737834637409897611039432546116551702920276247336809249908854024473918229430972762741753) (325739112235384108197384622941431423737994717177162520942965398114284908354018253120073058311435166272771666591268956312137364057576779471081694289468138503) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (917336036263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182175591513 : Int) * (-182175591513 : Int) * (841505403426712051005169 : Int) = (33187946143111437629169 : Int) * 917336036263 * 917336036263 := rfl
  have hBridge37 : (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) = N3.frac (33187946143111437629169) (841505403426712051005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G005082P08LogY ^ 2) = (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogY) := pow_two q11EdgeS000G005082P08LogY
  have hBridge39 : (q11EdgeS000G005082P08LogY ^ 2) = N3.frac (33187946143111437629169) (841505403426712051005169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 841505403426712051005169 - (33187946143111437629169 : Int) * 1) * (841505403426712051005169 : Int) = (808317457283600613376000 : Int) * 1 * 841505403426712051005169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G005082P08LogY ^ 2)) = N3.frac (808317457283600613376000) (841505403426712051005169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (325739112235384108197384622941431423737994717177162520942965398114284908354018253120073058311435166272771666591268956312137364057576779471081694289468138503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (841505403426712051005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (312892359178837190969032670470676371139470126021034074361058055795392774991911165890200453088383637843468816503224903088949006572387190925295289381158912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (808317457283600613376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (243429074676886923205919789175380701762782389889044626614568737834637409897611039432546116551702920276247336809249908854024473918229430972762741753 : Int) * 841505403426712051005169 * (312892359178837190969032670470676371139470126021034074361058055795392774991911165890200453088383637843468816503224903088949006572387190925295289381158912000 : Int) = (243429074676886923205919789175380701762782389889044626614568737834637409897611039432546116551702920276247336809249908854024473918229430972762741753 : Int) * 325739112235384108197384622941431423737994717177162520942965398114284908354018253120073058311435166272771666591268956312137364057576779471081694289468138503 * (808317457283600613376000 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G005082P08LogY) * q11EdgeS000G005082P08LogP6) / ((1 : Rat) - (q11EdgeS000G005082P08LogY ^ 2))) = N3.frac (243429074676886923205919789175380701762782389889044626614568737834637409897611039432546116551702920276247336809249908854024473918229430972762741753) (312892359178837190969032670470676371139470126021034074361058055795392774991911165890200453088383637843468816503224903088949006572387190925295289381158912000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (312892359178837190969032670470676371139470126021034074361058055795392774991911165890200453088383637843468816503224903088949006572387190925295289381158912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (156446179589418595484516335235338185569735063010517037180529027897696387495955582945100226544191818921734408251612451544474503286193595462647644690579456000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (243429074676886923205919789175380701762782389889044626614568737834637409897611039432546116551702920276247336809249908854024473918229430972762741753 : Int) * (156446179589418595484516335235338185569735063010517037180529027897696387495955582945100226544191818921734408251612451544474503286193595462647644690579456000 : Int) = (243429074676886923205919789175380701762782389889044626614568737834637409897611039432546116551702920276247336809249908854024473918229430972762741753 : Int) * 1 * 312892359178837190969032670470676371139470126021034074361058055795392774991911165890200453088383637843468816503224903088949006572387190925295289381158912000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G005082P08LogY) * q11EdgeS000G005082P08LogP6) / ((1 : Rat) - (q11EdgeS000G005082P08LogY ^ 2)))) = N3.frac (243429074676886923205919789175380701762782389889044626614568737834637409897611039432546116551702920276247336809249908854024473918229430972762741753) (156446179589418595484516335235338185569735063010517037180529027897696387495955582945100226544191818921734408251612451544474503286193595462647644690579456000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G005082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G005082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G005082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G005082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((735160444751 : Int) * 549755813888 - (367580222375 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G005082P08LogUp - q11EdgeS000G005082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735160444750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367580222375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (735160444750 : Int) = (1 : Int) * 1099511627776 * (367580222375 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G005082P08LogUp - q11EdgeS000G005082P08LogDown) / q11EdgeS000G005082P08LogDown) = N3.frac (1) (735160444750) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (149030009433023189596214715392064046237355191355848400879595121631654064294953585663107850661599350349877339325300819341610692405685495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (156446179589418595484516335235338185569735063010517037180529027897696387495955582945100226544191818921734408251612451544474503286193595462647644690579456000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12046355828385231852307757813121040288869599851809811862900735148122621837188579886772717443902770056973549435374158768924536753036906850623868641174618112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-59989439822605777331832910438792859083222738695604729744465841928003690722631203447999606036105178931196567823842389227102923640387288 : Int) * 156446179589418595484516335235338185569735063010517037180529027897696387495955582945100226544191818921734408251612451544474503286193595462647644690579456000 - (243429074676886923205919789175380701762782389889044626614568737834637409897611039432546116551702920276247336809249908854024473918229430972762741753 : Int) * 149030009433023189596214715392064046237355191355848400879595121631654064294953585663107850661599350349877339325300819341610692405685495) * (12046355828385231852307757813121040288869599851809811862900735148122621837188579886772717443902770056973549435374158768924536753036906850623868641174618112000 : Int) = (-4849051164871666247735199326530112575973802400535985416368732317460307301646465746122718363365663255505181703014433210844614763381760375622000357202047543781 : Int) * 149030009433023189596214715392064046237355191355848400879595121631654064294953585663107850661599350349877339325300819341610692405685495 * 156446179589418595484516335235338185569735063010517037180529027897696387495955582945100226544191818921734408251612451544474503286193595462647644690579456000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P08LogY) * q11EdgeS000G005082P08LogP6) / ((1 : Rat) - (q11EdgeS000G005082P08LogY ^ 2))))) = N3.frac (-4849051164871666247735199326530112575973802400535985416368732317460307301646465746122718363365663255505181703014433210844614763381760375622000357202047543781) (12046355828385231852307757813121040288869599851809811862900735148122621837188579886772717443902770056973549435374158768924536753036906850623868641174618112000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G005082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12046355828385231852307757813121040288869599851809811862900735148122621837188579886772717443902770056973549435374158768924536753036906850623868641174618112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (45953200639286925706130057575687562137106322676886794520953121750345694874529189631548757339106636264700124494072566104601046573779704477782702030848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4849051164871666247735199326530112575973802400535985416368732317460307301646465746122718363365663255505181703014433210844614763381760375622000357202047543781 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 12046355828385231852307757813121040288869599851809811862900735148122621837188579886772717443902770056973549435374158768924536753036906850623868641174618112000) * (45953200639286925706130057575687562137106322676886794520953121750345694874529189631548757339106636264700124494072566104601046573779704477782702030848000000000000000000000 : Int) = (13354669241315542625467489222608394596481728712075861827537846837601774767606759421845819076118935006540387505802971046001543032927175828221339237257995658480869465067491 : Int) * 12046355828385231852307757813121040288869599851809811862900735148122621837188579886772717443902770056973549435374158768924536753036906850623868641174618112000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P08LogY) * q11EdgeS000G005082P08LogP6) / ((1 : Rat) - (q11EdgeS000G005082P08LogY ^ 2))))) + ((q11EdgeS000G005082P08LogK : Rat) * L2.lo)) = N3.frac (13354669241315542625467489222608394596481728712075861827537846837601774767606759421845819076118935006540387505802971046001543032927175828221339237257995658480869465067491) (45953200639286925706130057575687562137106322676886794520953121750345694874529189631548757339106636264700124494072566104601046573779704477782702030848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (149030009433023189596214715392064046237355191355848400879595121631654064294953585663107850661599350349877339325300819341610692405685495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (156446179589418595484516335235338185569735063010517037180529027897696387495955582945100226544191818921734408251612451544474503286193595462647644690579456000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (12046355828385231852307757813121040288869599851809811862900735148122621837188579886772717443902770056973549435374158768924536753036906850623868641174618112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-59989439822605777331832910438792859083222738695604729744465841928003690722631203447999606036105178931196567823842389227102923640387288 : Int) * 156446179589418595484516335235338185569735063010517037180529027897696387495955582945100226544191818921734408251612451544474503286193595462647644690579456000 + (243429074676886923205919789175380701762782389889044626614568737834637409897611039432546116551702920276247336809249908854024473918229430972762741753 : Int) * 149030009433023189596214715392064046237355191355848400879595121631654064294953585663107850661599350349877339325300819341610692405685495) * (12046355828385231852307757813121040288869599851809811862900735148122621837188579886772717443902770056973549435374158768924536753036906850623868641174618112000 : Int) = (-4849051127383588747494613152818465042965174329067497373455859818816721675112304621890618290753561306542931980472343342220128799861991392214667987396585313819 : Int) * 149030009433023189596214715392064046237355191355848400879595121631654064294953585663107850661599350349877339325300819341610692405685495 * 156446179589418595484516335235338185569735063010517037180529027897696387495955582945100226544191818921734408251612451544474503286193595462647644690579456000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P08LogY) * q11EdgeS000G005082P08LogP6) / ((1 : Rat) - (q11EdgeS000G005082P08LogY ^ 2))))) = N3.frac (-4849051127383588747494613152818465042965174329067497373455859818816721675112304621890618290753561306542931980472343342220128799861991392214667987396585313819) (12046355828385231852307757813121040288869599851809811862900735148122621837188579886772717443902770056973549435374158768924536753036906850623868641174618112000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12046355828385231852307757813121040288869599851809811862900735148122621837188579886772717443902770056973549435374158768924536753036906850623868641174618112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735160444750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12046355828385231852307757813121040288869599851809811862900735148122621837188579886772717443902770056973549435374158768924536753036906850623868641174618112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4849051127383588747494613152818465042965174329067497373455859818816721675112304621890618290753561306542931980472343342220128799861991392214667987396585313819 : Int) * 735160444750 + (1 : Int) * 12046355828385231852307757813121040288869599851809811862900735148122621837188579886772717443902770056973549435374158768924536753036906850623868641174618112000) * (12046355828385231852307757813121040288869599851809811862900735148122621837188579886772717443902770056973549435374158768924536753036906850623868641174618112000 : Int) = (-4849051127367202724668695556614296091976301038916409440005384534845860652875399754958591232878080149619733998448469567371779059716475304513001817400129082907 : Int) * 12046355828385231852307757813121040288869599851809811862900735148122621837188579886772717443902770056973549435374158768924536753036906850623868641174618112000 * 735160444750 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P08LogY) * q11EdgeS000G005082P08LogP6) / ((1 : Rat) - (q11EdgeS000G005082P08LogY ^ 2))))) + ((q11EdgeS000G005082P08LogUp - q11EdgeS000G005082P08LogDown) / q11EdgeS000G005082P08LogDown)) = N3.frac (-4849051127367202724668695556614296091976301038916409440005384534845860652875399754958591232878080149619733998448469567371779059716475304513001817400129082907) (12046355828385231852307757813121040288869599851809811862900735148122621837188579886772717443902770056973549435374158768924536753036906850623868641174618112000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G005082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12046355828385231852307757813121040288869599851809811862900735148122621837188579886772717443902770056973549435374158768924536753036906850623868641174618112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (45953200639286925706130057575687562137106322676886794520953121750345694874529189631548757339106636264700124494072566104601046573779704477782702030848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4849051127367202724668695556614296091976301038916409440005384534845860652875399754958591232878080149619733998448469567371779059716475304513001817400129082907 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 12046355828385231852307757813121040288869599851809811862900735148122621837188579886772717443902770056973549435374158768924536753036906850623868641174618112000) * (45953200639286925706130057575687562137106322676886794520953121750345694874529189631548757339106636264700124494072566104601046573779704477782702030848000000000000000000000 : Int) = (13354669384383717075687788469374300800132428783153960188180155578088898106817142746706390946254325043208098466228792020465231895158084145321570699946271444783908514754589 : Int) * 12046355828385231852307757813121040288869599851809811862900735148122621837188579886772717443902770056973549435374158768924536753036906850623868641174618112000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P08LogY) * q11EdgeS000G005082P08LogP6) / ((1 : Rat) - (q11EdgeS000G005082P08LogY ^ 2))))) + ((q11EdgeS000G005082P08LogUp - q11EdgeS000G005082P08LogDown) / q11EdgeS000G005082P08LogDown)) + ((q11EdgeS000G005082P08LogK : Rat) * L2.hi)) = N3.frac (13354669384383717075687788469374300800132428783153960188180155578088898106817142746706390946254325043208098466228792020465231895158084145321570699946271444783908514754589) (45953200639286925706130057575687562137106322676886794520953121750345694874529189631548757339106636264700124494072566104601046573779704477782702030848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (45953200639286925706130057575687562137106322676886794520953121750345694874529189631548757339106636264700124494072566104601046573779704477782702030848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319534089283 : Int) * 45953200639286925706130057575687562137106322676886794520953121750345694874529189631548757339106636264700124494072566104601046573779704477782702030848000000000000000000000 ≤ (13354669241315542625467489222608394596481728712075861827537846837601774767606759421845819076118935006540387505802971046001543032927175828221339237257995658480869465067491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15410027739322150318212753349006221356814305052290139025170796645346605457182685721721257954275471481038798777643623340105723577032862978266821125457764892131399110230016 rfl
  have hInt115 : (13354669241315542625467489222608394596481728712075861827537846837601774767606759421845819076118935006540387505802971046001543032927175828221339237257995658480869465067491 : Int) * 1099511627776 < ((319534089283 : Int)+1) * 45953200639286925706130057575687562137106322676886794520953121750345694874529189631548757339106636264700124494072566104601046573779704477782702030848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30543172899964775387917304226681340780292017624596655495782325104999089417346503909827499384831164783661325716428942764495322996746841499515880905390235107868600889769983 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P08LogY) * q11EdgeS000G005082P08LogP6) / ((1 : Rat) - (q11EdgeS000G005082P08LogY ^ 2))))) + ((q11EdgeS000G005082P08LogK : Rat) * L2.lo))) = N3.frac (319534089283) 1099511627776 := root129_rdn_cert (319534089283 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (45953200639286925706130057575687562137106322676886794520953121750345694874529189631548757339106636264700124494072566104601046573779704477782702030848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319534092707 : Int)-1) * 45953200639286925706130057575687562137106322676886794520953121750345694874529189631548757339106636264700124494072566104601046573779704477782702030848000000000000000000000 < (13354669384383717075687788469374300800132428783153960188180155578088898106817142746706390946254325043208098466228792020465231895158084145321570699946271444783908514754589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22725612162630564844433905366198814914910609801254469950384383074922225982140962105124066913426742330183393300982916807830712042996707214833288201614555629284664555864063 rfl
  have hInt119 : (13354669384383717075687788469374300800132428783153960188180155578088898106817142746706390946254325043208098466228792020465231895158084145321570699946271444783908514754589 : Int) * 1099511627776 ≤ (319534092707 : Int) * 45953200639286925706130057575687562137106322676886794520953121750345694874529189631548757339106636264700124494072566104601046573779704477782702030848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23227588476656360861696152209488747222195712875632324570568738675423468892388227526424690425679893934516731193089649296770334530782997262949413829233444370715335444135936 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P08LogY) * q11EdgeS000G005082P08LogP6) / ((1 : Rat) - (q11EdgeS000G005082P08LogY ^ 2))))) + ((q11EdgeS000G005082P08LogUp - q11EdgeS000G005082P08LogDown) / q11EdgeS000G005082P08LogDown)) + ((q11EdgeS000G005082P08LogK : Rat) * L2.hi))) = N3.frac (319534092707) 1099511627776 := root129_rup_cert (319534092707 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G005082P08LogPositive.lo = N3.frac (319534089283) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G005082P08LogPositive.hi = N3.frac (319534092707) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319534089283 : Int) * 1099511627776 = (319534089283 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P08LogY) * q11EdgeS000G005082P08LogP6) / ((1 : Rat) - (q11EdgeS000G005082P08LogY ^ 2))))) + ((q11EdgeS000G005082P08LogK : Rat) * L2.lo))) = q11EdgeS000G005082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319534092707 : Int) * 1099511627776 = (319534092707 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G005082P08LogY * q11EdgeS000G005082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P08LogY) * q11EdgeS000G005082P08LogP6) / ((1 : Rat) - (q11EdgeS000G005082P08LogY ^ 2))))) + ((q11EdgeS000G005082P08LogUp - q11EdgeS000G005082P08LogDown) / q11EdgeS000G005082P08LogDown)) + ((q11EdgeS000G005082P08LogK : Rat) * L2.hi))) = q11EdgeS000G005082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G005082P08LogValue : QI := ⟨((319534089283 : Rat) / 1099511627776), ((319534092707 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G005082P08LogValue_exact : logI q11EdgeS000G005082P08LogArgument = q11EdgeS000G005082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G005082P08LogArgument q11EdgeS000G005082P08LogK q11EdgeS000G005082P08LogPositive q11EdgeS000G005082P08LogValue q11EdgeS000G005082P08LogK_exact q11EdgeS000G005082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P08LogArgument = N3.frac (8162211019150620714871785124809096607361) (6103732857230893568861166513834025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6103732857230893568861166513834025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103732857230893568861166513834024999999 rfl
  have hInt7 : (0 : Int) * 6103732857230893568861166513834025000000 < (8162211019150620714871785124809096607361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8162211019150620714871785124809096607360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G005082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082P08LogPositive.lo = N3.frac (319534089283) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G005082P08LogPositive.hi = N3.frac (319534092707) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G005082P08LogValue.lo = N3.frac (319534089283) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G005082P08LogValue.hi = N3.frac (319534092707) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319534089283 : Int) * 1099511627776 = (319534089283 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G005082P08LogPositive.lo = q11EdgeS000G005082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319534092707 : Int) * 1099511627776 = (319534092707 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G005082P08LogPositive.hi = q11EdgeS000G005082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G005082P08AtanMagnitude : Rat := ((90341803338474851519 : Rat) / 754711006250000000)
def q11EdgeS000G005082P08AtanReduced : Rat := ((754711006250000000 : Rat) / 90341803338474851519)
def q11EdgeS000G005082P08AtanRatio : Rat := ((754711006250000000 : Rat) / 90341803338474851519)
def q11EdgeS000G005082P08AtanDown : Rat := ((4592633179 : Rat) / 549755813888)
def q11EdgeS000G005082P08AtanUp : Rat := ((9185266359 : Rat) / 1099511627776)
def q11EdgeS000G005082P08AtanIndex : Nat := 0
theorem q11EdgeS000G005082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G005082P08AtanArgument = q11EdgeS000G005082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G005082P08AtanArgument = N3.frac (90341803338474851519) (754711006250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (0 : Int) * 754711006250000000 ≤ (90341803338474851519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90341803338474851519 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G005082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G005082P08AtanMagnitude = N3.frac (90341803338474851519) (754711006250000000) := rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (90341803338474851519 : Int) * 754711006250000000 = (90341803338474851519 : Int) * 754711006250000000 := rfl
  have hBridge11 : q11EdgeS000G005082P08AtanArgument = q11EdgeS000G005082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G005082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G005082P08AtanMagnitude = q11EdgeS000G005082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G005082P08AtanMagnitude = N3.frac (90341803338474851519) (754711006250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (1 : Int) * 754711006250000000 < (90341803338474851519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89587092332224851518 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G005082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90341803338474851519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (90341803338474851519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 754711006250000000 * (90341803338474851519 : Int) = (754711006250000000 : Int) * 1 * (90341803338474851519 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G005082P08AtanMagnitude) = N3.frac (754711006250000000) (90341803338474851519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G005082P08AtanReduced = N3.frac (754711006250000000) (90341803338474851519) := rfl
  have hInt14 : (90341803338474851519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (90341803338474851519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (754711006250000000 : Int) * 90341803338474851519 = (754711006250000000 : Int) * 90341803338474851519 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G005082P08AtanMagnitude) = q11EdgeS000G005082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G005082P08AtanIndex_exact : atIdx q11EdgeS000G005082P08AtanReduced = q11EdgeS000G005082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G005082P08AtanReduced = N3.frac (754711006250000000) (90341803338474851519) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (90341803338474851519 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90341803338474851518 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (754711006250000000 : Int) * 8 < (1 : Int) * 90341803338474851519 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84304115288474851518 rfl
  have hBridge13 : q11EdgeS000G005082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G005082P08AtanIndex]
theorem q11EdgeS000G005082P08AtanRatio_exact : (q11EdgeS000G005082P08AtanReduced - (q11EdgeS000G005082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G005082P08AtanReduced * ((q11EdgeS000G005082P08AtanIndex : Rat) / 4)) = q11EdgeS000G005082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G005082P08AtanReduced = N3.frac (754711006250000000) (90341803338474851519) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G005082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G005082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G005082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G005082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (90341803338474851519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90341803338474851519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((754711006250000000 : Int) * 1 - (0 : Int) * 90341803338474851519) * (90341803338474851519 : Int) = (754711006250000000 : Int) * 90341803338474851519 * 1 := rfl
  have hBridge16 : (q11EdgeS000G005082P08AtanReduced - ((q11EdgeS000G005082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (754711006250000000) (90341803338474851519) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (90341803338474851519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (754711006250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 90341803338474851519 * 1 := rfl
  have hBridge22 : (q11EdgeS000G005082P08AtanReduced * ((q11EdgeS000G005082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G005082P08AtanReduced * ((q11EdgeS000G005082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (90341803338474851519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90341803338474851519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (754711006250000000 : Int) * 1 * (90341803338474851519 : Int) = (754711006250000000 : Int) * 90341803338474851519 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082P08AtanReduced - ((q11EdgeS000G005082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082P08AtanReduced * ((q11EdgeS000G005082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (754711006250000000) (90341803338474851519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G005082P08AtanRatio = N3.frac (754711006250000000) (90341803338474851519) := rfl
  have hInt35 : (90341803338474851519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (90341803338474851519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (754711006250000000 : Int) * 90341803338474851519 = (754711006250000000 : Int) * 90341803338474851519 := rfl
  have hBridge38 : ((q11EdgeS000G005082P08AtanReduced - ((q11EdgeS000G005082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082P08AtanReduced * ((q11EdgeS000G005082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G005082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G005082P08AtanDown_exact : rdn q11EdgeS000G005082P08AtanRatio = q11EdgeS000G005082P08AtanDown := by
  have hBridge1 : q11EdgeS000G005082P08AtanRatio = N3.frac (754711006250000000) (90341803338474851519) := rfl
  have hInt2 : 0 < (90341803338474851519 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9185266358 : Int) * 90341803338474851519 ≤ (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56455268913484102198 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 < ((9185266358 : Int)+1) * 90341803338474851519 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33886534424990749320 rfl
  have hBridge5 : (rdn q11EdgeS000G005082P08AtanRatio) = N3.frac (9185266358) 1099511627776 := root129_rdn_cert (9185266358 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082P08AtanDown = N3.frac (4592633179) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9185266358 : Int) * 549755813888 = (4592633179 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G005082P08AtanRatio) = q11EdgeS000G005082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G005082P08AtanUp_exact : rup q11EdgeS000G005082P08AtanRatio = q11EdgeS000G005082P08AtanUp := by
  have hBridge1 : q11EdgeS000G005082P08AtanRatio = N3.frac (754711006250000000) (90341803338474851519) := rfl
  have hInt2 : 0 < (90341803338474851519 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9185266359 : Int)-1) * 90341803338474851519 < (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56455268913484102197 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 ≤ (9185266359 : Int) * 90341803338474851519 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33886534424990749321 rfl
  have hBridge5 : (rup q11EdgeS000G005082P08AtanRatio) = N3.frac (9185266359) 1099511627776 := root129_rup_cert (9185266359 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082P08AtanUp = N3.frac (9185266359) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9185266359 : Int) * 1099511627776 = (9185266359 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G005082P08AtanRatio) = q11EdgeS000G005082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G005082P08AtanH0 : Rat := ((8737585636900236924964866364689612868369002305922699441618939637782772244228334698490703818626883027422718008314181870557 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G005082P08AtanH1 : Rat := ((9636569249918819636557115684682078486705191984767442780646650036988067950218667341589355754776283 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G005082P08AtanH2 : Rat := ((19130687233284372074259108314400460573464937924338701847237469570814975917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G005082P08AtanH3 : Rat := ((9042550553237597708487527065730929572222117454159 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G005082P08AtanH4 : Rat := ((3324356173424578565627615 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G005082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082P08AtanP1 : Rat := ((21092279516851646041 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G005082P08AtanP2 : Rat := ((444884255216999506947658893291150973681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G005082P08AtanP3 : Rat := ((9383623063683318750032996585111099196925061605464718846921 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G005082P08AtanP4 : Rat := ((197922000539984353014641887487443458336622914264201071085586079741394354689761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G005082P08AtanP5 : Rat := ((4174626157923812396237921467973846541993199585654765814006756422802153681677353281226960738886201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G005082P08AtanP6 : Rat := ((88052381801289513133846842048244162553679432130835753102597496080552297875457999443992903501060942743093583831180241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G005082P08AtanH6_exact : hsum (-q11EdgeS000G005082P08AtanDown ^ 2) 6 0 = q11EdgeS000G005082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G005082P08AtanDown = N3.frac (4592633179) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4592633179 : Int) * (4592633179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21092279516851646041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P08AtanDown ^ 2) = (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) := pow_two q11EdgeS000G005082P08AtanDown
  have hBridge8 : (q11EdgeS000G005082P08AtanDown ^ 2) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P08AtanDown ^ 2)) = N3.frac (-21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G005082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G005082P08AtanH5_exact : hsum (-q11EdgeS000G005082P08AtanDown ^ 2) 5 1 = q11EdgeS000G005082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G005082P08AtanDown = N3.frac (4592633179) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4592633179 : Int) * (4592633179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21092279516851646041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P08AtanDown ^ 2) = (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) := pow_two q11EdgeS000G005082P08AtanDown
  have hBridge8 : (q11EdgeS000G005082P08AtanDown ^ 2) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P08AtanDown ^ 2)) = N3.frac (-21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-21092279516851646041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P08AtanDown ^ 2)) * q11EdgeS000G005082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082P08AtanDown ^ 2)) * q11EdgeS000G005082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082P08AtanDown ^ 2)) * q11EdgeS000G005082P08AtanH6)) = q11EdgeS000G005082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P08AtanDown ^ 2) 5 0 q11EdgeS000G005082P08AtanH6 q11EdgeS000G005082P08AtanH5 q11EdgeS000G005082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2d938297e8a771e5 : q11EdgeS000G005082P08AtanH4 = N3.frac (3324356173424578565627615) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G005082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P08AtanH4_exact : hsum (-q11EdgeS000G005082P08AtanDown ^ 2) 4 2 = q11EdgeS000G005082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G005082P08AtanDown = N3.frac (4592633179) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4592633179 : Int) * (4592633179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21092279516851646041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P08AtanDown ^ 2) = (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) := pow_two q11EdgeS000G005082P08AtanDown
  have hBridge8 : (q11EdgeS000G005082P08AtanDown ^ 2) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P08AtanDown ^ 2)) = N3.frac (-21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P08AtanH4 = N3.frac (3324356173424578565627615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2d938297e8a771e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21092279516851646041 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-21092279516851646041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P08AtanDown ^ 2)) * q11EdgeS000G005082P08AtanH5) = N3.frac (-21092279516851646041) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-21092279516851646041 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324356173424578565627615 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082P08AtanDown ^ 2)) * q11EdgeS000G005082P08AtanH5)) = N3.frac (3324356173424578565627615) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324356173424578565627615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324356173424578565627615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082P08AtanDown ^ 2)) * q11EdgeS000G005082P08AtanH5)) = q11EdgeS000G005082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P08AtanDown ^ 2) 4 1 q11EdgeS000G005082P08AtanH5 q11EdgeS000G005082P08AtanH4 q11EdgeS000G005082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_60de99552f2ad4f9 : q11EdgeS000G005082P08AtanH3 = N3.frac (9042550553237597708487527065730929572222117454159) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G005082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P08AtanH3_exact : hsum (-q11EdgeS000G005082P08AtanDown ^ 2) 3 3 = q11EdgeS000G005082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G005082P08AtanDown = N3.frac (4592633179) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4592633179 : Int) * (4592633179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21092279516851646041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P08AtanDown ^ 2) = (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) := pow_two q11EdgeS000G005082P08AtanDown
  have hBridge8 : (q11EdgeS000G005082P08AtanDown ^ 2) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P08AtanDown ^ 2)) = N3.frac (-21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P08AtanH3 = N3.frac (9042550553237597708487527065730929572222117454159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_60de99552f2ad4f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P08AtanH4 = N3.frac (3324356173424578565627615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2d938297e8a771e5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-21092279516851646041 : Int) * (3324356173424578565627615 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-70118249623442556824690957295944556995022215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P08AtanDown ^ 2)) * q11EdgeS000G005082P08AtanH4) = N3.frac (-70118249623442556824690957295944556995022215) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-70118249623442556824690957295944556995022215 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042550553237597708487527065730929572222117454159 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082P08AtanDown ^ 2)) * q11EdgeS000G005082P08AtanH4)) = N3.frac (9042550553237597708487527065730929572222117454159) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042550553237597708487527065730929572222117454159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042550553237597708487527065730929572222117454159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082P08AtanDown ^ 2)) * q11EdgeS000G005082P08AtanH4)) = q11EdgeS000G005082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P08AtanDown ^ 2) 3 2 q11EdgeS000G005082P08AtanH4 q11EdgeS000G005082P08AtanH3 q11EdgeS000G005082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8acd2a3f51f72636 : q11EdgeS000G005082P08AtanH2 = N3.frac (19130687233284372074259108314400460573464937924338701847237469570814975917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G005082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P08AtanH2_exact : hsum (-q11EdgeS000G005082P08AtanDown ^ 2) 2 4 = q11EdgeS000G005082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G005082P08AtanDown = N3.frac (4592633179) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4592633179 : Int) * (4592633179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21092279516851646041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P08AtanDown ^ 2) = (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) := pow_two q11EdgeS000G005082P08AtanDown
  have hBridge8 : (q11EdgeS000G005082P08AtanDown ^ 2) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P08AtanDown ^ 2)) = N3.frac (-21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P08AtanH2 = N3.frac (19130687233284372074259108314400460573464937924338701847237469570814975917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8acd2a3f51f72636
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P08AtanH3 = N3.frac (9042550553237597708487527065730929572222117454159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_60de99552f2ad4f9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-21092279516851646041 : Int) * (9042550553237597708487527065730929572222117454159 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-190728003814148902006987166290796145907229303521936734609515511334519 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P08AtanDown ^ 2)) * q11EdgeS000G005082P08AtanH3) = N3.frac (-190728003814148902006987166290796145907229303521936734609515511334519) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-190728003814148902006987166290796145907229303521936734609515511334519 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130687233284372074259108314400460573464937924338701847237469570814975917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082P08AtanDown ^ 2)) * q11EdgeS000G005082P08AtanH3)) = N3.frac (19130687233284372074259108314400460573464937924338701847237469570814975917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130687233284372074259108314400460573464937924338701847237469570814975917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130687233284372074259108314400460573464937924338701847237469570814975917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082P08AtanDown ^ 2)) * q11EdgeS000G005082P08AtanH3)) = q11EdgeS000G005082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P08AtanDown ^ 2) 2 3 q11EdgeS000G005082P08AtanH3 q11EdgeS000G005082P08AtanH2 q11EdgeS000G005082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0fad4149c97bb605 : q11EdgeS000G005082P08AtanH1 = N3.frac (9636569249918819636557115684682078486705191984767442780646650036988067950218667341589355754776283) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G005082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P08AtanH1_exact : hsum (-q11EdgeS000G005082P08AtanDown ^ 2) 1 5 = q11EdgeS000G005082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G005082P08AtanDown = N3.frac (4592633179) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4592633179 : Int) * (4592633179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21092279516851646041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P08AtanDown ^ 2) = (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) := pow_two q11EdgeS000G005082P08AtanDown
  have hBridge8 : (q11EdgeS000G005082P08AtanDown ^ 2) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P08AtanDown ^ 2)) = N3.frac (-21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P08AtanH1 = N3.frac (9636569249918819636557115684682078486705191984767442780646650036988067950218667341589355754776283) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0fad4149c97bb605
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P08AtanH2 = N3.frac (19130687233284372074259108314400460573464937924338701847237469570814975917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8acd2a3f51f72636
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-21092279516851646041 : Int) * (19130687233284372074259108314400460573464937924338701847237469570814975917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-403509802473899248548653700080467849978809458861708762854092053587453205707014959555223394597 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P08AtanDown ^ 2)) * q11EdgeS000G005082P08AtanH2) = N3.frac (-403509802473899248548653700080467849978809458861708762854092053587453205707014959555223394597) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-403509802473899248548653700080467849978809458861708762854092053587453205707014959555223394597 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636569249918819636557115684682078486705191984767442780646650036988067950218667341589355754776283 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082P08AtanDown ^ 2)) * q11EdgeS000G005082P08AtanH2)) = N3.frac (9636569249918819636557115684682078486705191984767442780646650036988067950218667341589355754776283) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636569249918819636557115684682078486705191984767442780646650036988067950218667341589355754776283 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636569249918819636557115684682078486705191984767442780646650036988067950218667341589355754776283 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082P08AtanDown ^ 2)) * q11EdgeS000G005082P08AtanH2)) = q11EdgeS000G005082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P08AtanDown ^ 2) 1 4 q11EdgeS000G005082P08AtanH2 q11EdgeS000G005082P08AtanH1 q11EdgeS000G005082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ec879060eb782b35 : q11EdgeS000G005082P08AtanH0 = N3.frac (8737585636900236924964866364689612868369002305922699441618939637782772244228334698490703818626883027422718008314181870557) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G005082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P08AtanH0_exact : hsum (-q11EdgeS000G005082P08AtanDown ^ 2) 0 6 = q11EdgeS000G005082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G005082P08AtanDown = N3.frac (4592633179) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4592633179 : Int) * (4592633179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21092279516851646041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P08AtanDown ^ 2) = (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) := pow_two q11EdgeS000G005082P08AtanDown
  have hBridge8 : (q11EdgeS000G005082P08AtanDown ^ 2) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P08AtanDown ^ 2)) = N3.frac (-21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P08AtanH0 = N3.frac (8737585636900236924964866364689612868369002305922699441618939637782772244228334698490703818626883027422718008314181870557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ec879060eb782b35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P08AtanH1 = N3.frac (9636569249918819636557115684682078486705191984767442780646650036988067950218667341589355754776283) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0fad4149c97bb605
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-21092279516851646041 : Int) * (9636569249918819636557115684682078486705191984767442780646650036988067950218667341589355754776283 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-203257212202785150133567918234929045480674695718011465273907542759015818886726696523866056395865082559814816257645603 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P08AtanDown ^ 2)) * q11EdgeS000G005082P08AtanH1) = N3.frac (-203257212202785150133567918234929045480674695718011465273907542759015818886726696523866056395865082559814816257645603) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-203257212202785150133567918234929045480674695718011465273907542759015818886726696523866056395865082559814816257645603 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737585636900236924964866364689612868369002305922699441618939637782772244228334698490703818626883027422718008314181870557 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082P08AtanDown ^ 2)) * q11EdgeS000G005082P08AtanH1)) = N3.frac (8737585636900236924964866364689612868369002305922699441618939637782772244228334698490703818626883027422718008314181870557) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737585636900236924964866364689612868369002305922699441618939637782772244228334698490703818626883027422718008314181870557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737585636900236924964866364689612868369002305922699441618939637782772244228334698490703818626883027422718008314181870557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082P08AtanDown ^ 2)) * q11EdgeS000G005082P08AtanH1)) = q11EdgeS000G005082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P08AtanDown ^ 2) 0 5 q11EdgeS000G005082P08AtanH1 q11EdgeS000G005082P08AtanH0 q11EdgeS000G005082P08AtanH1_exact hBridge33
theorem q11EdgeS000G005082P08AtanP0_exact : (q11EdgeS000G005082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G005082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G005082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7afa2a0752696a55 : q11EdgeS000G005082P08AtanP1 = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G005082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P08AtanP1_exact : (q11EdgeS000G005082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G005082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G005082P08AtanP1 = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7afa2a0752696a55
  have hBridge2 : q11EdgeS000G005082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082P08AtanDown = N3.frac (4592633179) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4592633179 : Int) * (4592633179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21092279516851646041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P08AtanDown ^ 2) = (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) := pow_two q11EdgeS000G005082P08AtanDown
  have hBridge10 : (q11EdgeS000G005082P08AtanDown ^ 2) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (21092279516851646041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21092279516851646041 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P08AtanP0 * (q11EdgeS000G005082P08AtanDown ^ 2)) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21092279516851646041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (21092279516851646041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P08AtanP0 * (q11EdgeS000G005082P08AtanDown ^ 2)) = q11EdgeS000G005082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P08AtanDown ^ 2) 0 q11EdgeS000G005082P08AtanP0 q11EdgeS000G005082P08AtanP1 q11EdgeS000G005082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_25948e8f7a26331b : q11EdgeS000G005082P08AtanP2 = N3.frac (444884255216999506947658893291150973681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G005082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P08AtanP2_exact : (q11EdgeS000G005082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G005082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G005082P08AtanP2 = N3.frac (444884255216999506947658893291150973681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_25948e8f7a26331b
  have hBridge2 : q11EdgeS000G005082P08AtanP1 = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7afa2a0752696a55
  have hBridge3 : q11EdgeS000G005082P08AtanDown = N3.frac (4592633179) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4592633179 : Int) * (4592633179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21092279516851646041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P08AtanDown ^ 2) = (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) := pow_two q11EdgeS000G005082P08AtanDown
  have hBridge10 : (q11EdgeS000G005082P08AtanDown ^ 2) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21092279516851646041 : Int) * (21092279516851646041 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (444884255216999506947658893291150973681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P08AtanP1 * (q11EdgeS000G005082P08AtanDown ^ 2)) = N3.frac (444884255216999506947658893291150973681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (444884255216999506947658893291150973681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (444884255216999506947658893291150973681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P08AtanP1 * (q11EdgeS000G005082P08AtanDown ^ 2)) = q11EdgeS000G005082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P08AtanDown ^ 2) 1 q11EdgeS000G005082P08AtanP1 q11EdgeS000G005082P08AtanP2 q11EdgeS000G005082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_528123ce0a804521 : q11EdgeS000G005082P08AtanP3 = N3.frac (9383623063683318750032996585111099196925061605464718846921) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G005082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P08AtanP3_exact : (q11EdgeS000G005082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G005082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G005082P08AtanP3 = N3.frac (9383623063683318750032996585111099196925061605464718846921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_528123ce0a804521
  have hBridge2 : q11EdgeS000G005082P08AtanP2 = N3.frac (444884255216999506947658893291150973681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_25948e8f7a26331b
  have hBridge3 : q11EdgeS000G005082P08AtanDown = N3.frac (4592633179) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4592633179 : Int) * (4592633179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21092279516851646041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P08AtanDown ^ 2) = (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) := pow_two q11EdgeS000G005082P08AtanDown
  have hBridge10 : (q11EdgeS000G005082P08AtanDown ^ 2) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (444884255216999506947658893291150973681 : Int) * (21092279516851646041 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (9383623063683318750032996585111099196925061605464718846921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P08AtanP2 * (q11EdgeS000G005082P08AtanDown ^ 2)) = N3.frac (9383623063683318750032996585111099196925061605464718846921) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9383623063683318750032996585111099196925061605464718846921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (9383623063683318750032996585111099196925061605464718846921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P08AtanP2 * (q11EdgeS000G005082P08AtanDown ^ 2)) = q11EdgeS000G005082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P08AtanDown ^ 2) 2 q11EdgeS000G005082P08AtanP2 q11EdgeS000G005082P08AtanP3 q11EdgeS000G005082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3ceb1d2abb9aab87 : q11EdgeS000G005082P08AtanP4 = N3.frac (197922000539984353014641887487443458336622914264201071085586079741394354689761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G005082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P08AtanP4_exact : (q11EdgeS000G005082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G005082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G005082P08AtanP4 = N3.frac (197922000539984353014641887487443458336622914264201071085586079741394354689761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3ceb1d2abb9aab87
  have hBridge2 : q11EdgeS000G005082P08AtanP3 = N3.frac (9383623063683318750032996585111099196925061605464718846921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_528123ce0a804521
  have hBridge3 : q11EdgeS000G005082P08AtanDown = N3.frac (4592633179) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4592633179 : Int) * (4592633179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21092279516851646041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P08AtanDown ^ 2) = (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) := pow_two q11EdgeS000G005082P08AtanDown
  have hBridge10 : (q11EdgeS000G005082P08AtanDown ^ 2) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9383623063683318750032996585111099196925061605464718846921 : Int) * (21092279516851646041 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (197922000539984353014641887487443458336622914264201071085586079741394354689761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P08AtanP3 * (q11EdgeS000G005082P08AtanDown ^ 2)) = N3.frac (197922000539984353014641887487443458336622914264201071085586079741394354689761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (197922000539984353014641887487443458336622914264201071085586079741394354689761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (197922000539984353014641887487443458336622914264201071085586079741394354689761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P08AtanP3 * (q11EdgeS000G005082P08AtanDown ^ 2)) = q11EdgeS000G005082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P08AtanDown ^ 2) 3 q11EdgeS000G005082P08AtanP3 q11EdgeS000G005082P08AtanP4 q11EdgeS000G005082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6ccf65432e94cbec : q11EdgeS000G005082P08AtanP5 = N3.frac (4174626157923812396237921467973846541993199585654765814006756422802153681677353281226960738886201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G005082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P08AtanP5_exact : (q11EdgeS000G005082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G005082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G005082P08AtanP5 = N3.frac (4174626157923812396237921467973846541993199585654765814006756422802153681677353281226960738886201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ccf65432e94cbec
  have hBridge2 : q11EdgeS000G005082P08AtanP4 = N3.frac (197922000539984353014641887487443458336622914264201071085586079741394354689761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3ceb1d2abb9aab87
  have hBridge3 : q11EdgeS000G005082P08AtanDown = N3.frac (4592633179) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4592633179 : Int) * (4592633179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21092279516851646041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P08AtanDown ^ 2) = (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) := pow_two q11EdgeS000G005082P08AtanDown
  have hBridge10 : (q11EdgeS000G005082P08AtanDown ^ 2) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (197922000539984353014641887487443458336622914264201071085586079741394354689761 : Int) * (21092279516851646041 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4174626157923812396237921467973846541993199585654765814006756422802153681677353281226960738886201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P08AtanP4 * (q11EdgeS000G005082P08AtanDown ^ 2)) = N3.frac (4174626157923812396237921467973846541993199585654765814006756422802153681677353281226960738886201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4174626157923812396237921467973846541993199585654765814006756422802153681677353281226960738886201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4174626157923812396237921467973846541993199585654765814006756422802153681677353281226960738886201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P08AtanP4 * (q11EdgeS000G005082P08AtanDown ^ 2)) = q11EdgeS000G005082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P08AtanDown ^ 2) 4 q11EdgeS000G005082P08AtanP4 q11EdgeS000G005082P08AtanP5 q11EdgeS000G005082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_276ef4cc0078140b : q11EdgeS000G005082P08AtanP6 = N3.frac (88052381801289513133846842048244162553679432130835753102597496080552297875457999443992903501060942743093583831180241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G005082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P08AtanP6_exact : (q11EdgeS000G005082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G005082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G005082P08AtanP6 = N3.frac (88052381801289513133846842048244162553679432130835753102597496080552297875457999443992903501060942743093583831180241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_276ef4cc0078140b
  have hBridge2 : q11EdgeS000G005082P08AtanP5 = N3.frac (4174626157923812396237921467973846541993199585654765814006756422802153681677353281226960738886201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ccf65432e94cbec
  have hBridge3 : q11EdgeS000G005082P08AtanDown = N3.frac (4592633179) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4592633179 : Int) * (4592633179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21092279516851646041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P08AtanDown ^ 2) = (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanDown) := pow_two q11EdgeS000G005082P08AtanDown
  have hBridge10 : (q11EdgeS000G005082P08AtanDown ^ 2) = N3.frac (21092279516851646041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4174626157923812396237921467973846541993199585654765814006756422802153681677353281226960738886201 : Int) * (21092279516851646041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (88052381801289513133846842048244162553679432130835753102597496080552297875457999443992903501060942743093583831180241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P08AtanP5 * (q11EdgeS000G005082P08AtanDown ^ 2)) = N3.frac (88052381801289513133846842048244162553679432130835753102597496080552297875457999443992903501060942743093583831180241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88052381801289513133846842048244162553679432130835753102597496080552297875457999443992903501060942743093583831180241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (88052381801289513133846842048244162553679432130835753102597496080552297875457999443992903501060942743093583831180241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P08AtanP5 * (q11EdgeS000G005082P08AtanDown ^ 2)) = q11EdgeS000G005082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P08AtanDown ^ 2) 5 q11EdgeS000G005082P08AtanP5 q11EdgeS000G005082P08AtanP6 q11EdgeS000G005082P08AtanP5_exact hBridge19
def q11EdgeS000G005082P08AtanSeries : QI := ⟨((157665335172347825083111992964876102879712693653221884923457977578750510013199420151758096976081796024801839672422877390003442188097277197276687867628533981 : Rat) / (45045 * 2 ^ 507)), ((157665335189513250308818034593313702824394179300105429124286011834838668550177730986344116980206699610972435926803408335958960733770883277948793294990559011 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G005082P08AtanShifted : QI := ⟨((157665335172347825083111992964876102879712693653221884923457977578750510013199420151758096976081796024801839672422877390003442188097277197276687867628533981 : Rat) / (45045 * 2 ^ 507)), ((157665335189513250308818034593313702824394179300105429124286011834838668550177730986344116980206699610972435926803408335958960733770883277948793294990559011 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G005082P08AtanPositive : QI := ⟨((562455979866789299393779407674301077309518429232268534945909030271646714950680549323132924958718282895888784434327097940619171811193202950346832939865809812405790276663721 : Rat) / (859165191650390625 * 2 ^ 507)), ((562455979867116703898938289143748287520069075609427406303640871635039630003858081920239016305342962182730928696488840279021481240076759504297765020570919329489068884149847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G005082P08AtanValue : QI := ⟨((858961886743 : Rat) / 549755813888), ((107370235843 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_e0298502480d20be : q11EdgeS000G005082P08AtanSeries.lo = N3.frac (157665335172347825083111992964876102879712693653221884923457977578750510013199420151758096976081796024801839672422877390003442188097277197276687867628533981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G005082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_574fea0c5a8f084c : q11EdgeS000G005082P08AtanSeries.hi = N3.frac (157665335189513250308818034593313702824394179300105429124286011834838668550177730986344116980206699610972435926803408335958960733770883277948793294990559011) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G005082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P08AtanSeries_exact : atser q11EdgeS000G005082P08AtanRatio = q11EdgeS000G005082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G005082P08AtanRatio q11EdgeS000G005082P08AtanDown q11EdgeS000G005082P08AtanUp q11EdgeS000G005082P08AtanH0 q11EdgeS000G005082P08AtanP6 q11EdgeS000G005082P08AtanSeries
    q11EdgeS000G005082P08AtanDown_exact q11EdgeS000G005082P08AtanUp_exact q11EdgeS000G005082P08AtanH0_exact q11EdgeS000G005082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P08AtanDown = N3.frac (4592633179) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G005082P08AtanUp = N3.frac (9185266359) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G005082P08AtanH0 = N3.frac (8737585636900236924964866364689612868369002305922699441618939637782772244228334698490703818626883027422718008314181870557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ec879060eb782b35
  have hBridge7 : q11EdgeS000G005082P08AtanP6 = N3.frac (88052381801289513133846842048244162553679432130835753102597496080552297875457999443992903501060942743093583831180241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_276ef4cc0078140b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (4592633179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4592633179 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G005082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4592633179 : Int) * (8737585636900236924964866364689612868369002305922699441618939637782772244228334698490703818626883027422718008314181870557 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (40128525700381874814554578675774630095936839605308097664823915655279401803443341188205367580487821213093541583344509514960361410703 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanH0) = N3.frac (40128525700381874814554578675774630095936839605308097664823915655279401803443341188205367580487821213093541583344509514960361410703) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4592633179 : Int) * (88052381801289513133846842048244162553679432130835753102597496080552297875457999443992903501060942743093583831180241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (404392290150578003003261274695138459637097528533954948698441451581866939867519618067445360859517747342950866205096309545816139 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanP6) = N3.frac (404392290150578003003261274695138459637097528533954948698441451581866939867519618067445360859517747342950866205096309545816139) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (404392290150578003003261274695138459637097528533954948698441451581866939867519618067445360859517747342950866205096309545816139 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (404392290150578003003261274695138459637097528533954948698441451581866939867519618067445360859517747342950866205096309545816139 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanP6) / (13 : Rat)) = N3.frac (404392290150578003003261274695138459637097528533954948698441451581866939867519618067445360859517747342950866205096309545816139) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((40128525700381874814554578675774630095936839605308097664823915655279401803443341188205367580487821213093541583344509514960361410703 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (404392290150578003003261274695138459637097528533954948698441451581866939867519618067445360859517747342950866205096309545816139 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (157665335172347825083111992964876102879712693653221884923457977578750510013199420151758096976081796024801839672422877390003442188097277197276687867628533981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanH0) - ((q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanP6) / (13 : Rat))) = N3.frac (157665335172347825083111992964876102879712693653221884923457977578750510013199420151758096976081796024801839672422877390003442188097277197276687867628533981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((40128525700381874814554578675774630095936839605308097664823915655279401803443341188205367580487821213093541583344509514960361410703 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (404392290150578003003261274695138459637097528533954948698441451581866939867519618067445360859517747342950866205096309545816139 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (157665335172347825083111995767314673623218254465822518560767502863836382753507214631957356438419689306712792879819228146461431274746779998594113020134377251 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanH0) + ((q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanP6) / (13 : Rat))) = N3.frac (157665335172347825083111995767314673623218254465822518560767502863836382753507214631957356438419689306712792879819228146461431274746779998594113020134377251) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9185266359 : Int) * 549755813888 - (4592633179 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G005082P08AtanUp - q11EdgeS000G005082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((157665335172347825083111995767314673623218254465822518560767502863836382753507214631957356438419689306712792879819228146461431274746779998594113020134377251 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (157665335189513250308818034593313702824394179300105429124286011834838668550177730986344116980206699610972435926803408335958960733770883277948793294990559011 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanH0) + ((q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G005082P08AtanUp - q11EdgeS000G005082P08AtanDown)) = N3.frac (157665335189513250308818034593313702824394179300105429124286011834838668550177730986344116980206699610972435926803408335958960733770883277948793294990559011) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G005082P08AtanSeries.lo = N3.frac (157665335172347825083111992964876102879712693653221884923457977578750510013199420151758096976081796024801839672422877390003442188097277197276687867628533981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0298502480d20be
  have hBridge52 : q11EdgeS000G005082P08AtanSeries.hi = N3.frac (157665335189513250308818034593313702824394179300105429124286011834838668550177730986344116980206699610972435926803408335958960733770883277948793294990559011) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_574fea0c5a8f084c
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (157665335172347825083111992964876102879712693653221884923457977578750510013199420151758096976081796024801839672422877390003442188097277197276687867628533981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (157665335172347825083111992964876102879712693653221884923457977578750510013199420151758096976081796024801839672422877390003442188097277197276687867628533981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanH0) - ((q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanP6) / (13 : Rat))) = q11EdgeS000G005082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (157665335189513250308818034593313702824394179300105429124286011834838668550177730986344116980206699610972435926803408335958960733770883277948793294990559011 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (157665335189513250308818034593313702824394179300105429124286011834838668550177730986344116980206699610972435926803408335958960733770883277948793294990559011 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanH0) + ((q11EdgeS000G005082P08AtanDown * q11EdgeS000G005082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G005082P08AtanUp - q11EdgeS000G005082P08AtanDown)) = q11EdgeS000G005082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0a43b07aaff3a040 : q11EdgeS000G005082P08AtanShifted.lo = N3.frac (157665335172347825083111992964876102879712693653221884923457977578750510013199420151758096976081796024801839672422877390003442188097277197276687867628533981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G005082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_78845da1b360e73e : q11EdgeS000G005082P08AtanShifted.hi = N3.frac (157665335189513250308818034593313702824394179300105429124286011834838668550177730986344116980206699610972435926803408335958960733770883277948793294990559011) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G005082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P08AtanShifted_exact : atanS q11EdgeS000G005082P08AtanReduced = q11EdgeS000G005082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G005082P08AtanReduced q11EdgeS000G005082P08AtanRatio q11EdgeS000G005082P08AtanIndex q11EdgeS000G005082P08AtanSeries q11EdgeS000G005082P08AtanShifted
    q11EdgeS000G005082P08AtanIndex_exact q11EdgeS000G005082P08AtanRatio_exact q11EdgeS000G005082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P08AtanSeries.lo = N3.frac (157665335172347825083111992964876102879712693653221884923457977578750510013199420151758096976081796024801839672422877390003442188097277197276687867628533981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0298502480d20be
  have hBridge5 : q11EdgeS000G005082P08AtanSeries.hi = N3.frac (157665335189513250308818034593313702824394179300105429124286011834838668550177730986344116980206699610972435926803408335958960733770883277948793294990559011) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_574fea0c5a8f084c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (157665335172347825083111992964876102879712693653221884923457977578750510013199420151758096976081796024801839672422877390003442188097277197276687867628533981 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (157665335172347825083111992964876102879712693653221884923457977578750510013199420151758096976081796024801839672422877390003442188097277197276687867628533981 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G005082P08AtanSeries.lo) = N3.frac (157665335172347825083111992964876102879712693653221884923457977578750510013199420151758096976081796024801839672422877390003442188097277197276687867628533981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (157665335189513250308818034593313702824394179300105429124286011834838668550177730986344116980206699610972435926803408335958960733770883277948793294990559011 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (157665335189513250308818034593313702824394179300105429124286011834838668550177730986344116980206699610972435926803408335958960733770883277948793294990559011 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G005082P08AtanSeries.hi) = N3.frac (157665335189513250308818034593313702824394179300105429124286011834838668550177730986344116980206699610972435926803408335958960733770883277948793294990559011) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G005082P08AtanShifted.lo = N3.frac (157665335172347825083111992964876102879712693653221884923457977578750510013199420151758096976081796024801839672422877390003442188097277197276687867628533981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a43b07aaff3a040
  have hBridge17 : q11EdgeS000G005082P08AtanShifted.hi = N3.frac (157665335189513250308818034593313702824394179300105429124286011834838668550177730986344116980206699610972435926803408335958960733770883277948793294990559011) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78845da1b360e73e
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (157665335172347825083111992964876102879712693653221884923457977578750510013199420151758096976081796024801839672422877390003442188097277197276687867628533981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (157665335172347825083111992964876102879712693653221884923457977578750510013199420151758096976081796024801839672422877390003442188097277197276687867628533981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G005082P08AtanSeries.lo) = q11EdgeS000G005082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (157665335189513250308818034593313702824394179300105429124286011834838668550177730986344116980206699610972435926803408335958960733770883277948793294990559011 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (157665335189513250308818034593313702824394179300105429124286011834838668550177730986344116980206699610972435926803408335958960733770883277948793294990559011 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G005082P08AtanSeries.hi) = q11EdgeS000G005082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G005082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a9a3788bc6b33d8f : q11EdgeS000G005082P08AtanPositive.lo = N3.frac (562455979866789299393779407674301077309518429232268534945909030271646714950680549323132924958718282895888784434327097940619171811193202950346832939865809812405790276663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G005082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba983c60fcdbc924 : q11EdgeS000G005082P08AtanPositive.hi = N3.frac (562455979867116703898938289143748287520069075609427406303640871635039630003858081920239016305342962182730928696488840279021481240076759504297765020570919329489068884149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G005082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P08AtanPositive_exact : atanP q11EdgeS000G005082P08AtanMagnitude = q11EdgeS000G005082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G005082P08AtanMagnitude q11EdgeS000G005082P08AtanReduced q11EdgeS000G005082P08AtanShifted q11EdgeS000G005082P08AtanPositive
    q11EdgeS000G005082P08AtanReduced_exact q11EdgeS000G005082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P08AtanMagnitude = N3.frac (90341803338474851519) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (1 : Int) * 754711006250000000 < (90341803338474851519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89587092332224851518 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G005082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G005082P08AtanShifted.lo = N3.frac (157665335172347825083111992964876102879712693653221884923457977578750510013199420151758096976081796024801839672422877390003442188097277197276687867628533981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a43b07aaff3a040
  have hBridge24 : q11EdgeS000G005082P08AtanShifted.hi = N3.frac (157665335189513250308818034593313702824394179300105429124286011834838668550177730986344116980206699610972435926803408335958960733770883277948793294990559011) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78845da1b360e73e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (157665335189513250308818034593313702824394179300105429124286011834838668550177730986344116980206699610972435926803408335958960733770883277948793294990559011 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (562455979866789299393779407674301077309518429232268534945909030271646714950680549323132924958718282895888784434327097940619171811193202950346832939865809812405790276663721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082P08AtanShifted.hi) = N3.frac (562455979866789299393779407674301077309518429232268534945909030271646714950680549323132924958718282895888784434327097940619171811193202950346832939865809812405790276663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (157665335172347825083111992964876102879712693653221884923457977578750510013199420151758096976081796024801839672422877390003442188097277197276687867628533981 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (562455979867116703898938289143748287520069075609427406303640871635039630003858081920239016305342962182730928696488840279021481240076759504297765020570919329489068884149847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082P08AtanShifted.lo) = N3.frac (562455979867116703898938289143748287520069075609427406303640871635039630003858081920239016305342962182730928696488840279021481240076759504297765020570919329489068884149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G005082P08AtanPositive.lo = N3.frac (562455979866789299393779407674301077309518429232268534945909030271646714950680549323132924958718282895888784434327097940619171811193202950346832939865809812405790276663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9a3788bc6b33d8f
  have hBridge46 : q11EdgeS000G005082P08AtanPositive.hi = N3.frac (562455979867116703898938289143748287520069075609427406303640871635039630003858081920239016305342962182730928696488840279021481240076759504297765020570919329489068884149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba983c60fcdbc924
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (562455979866789299393779407674301077309518429232268534945909030271646714950680549323132924958718282895888784434327097940619171811193202950346832939865809812405790276663721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (562455979866789299393779407674301077309518429232268534945909030271646714950680549323132924958718282895888784434327097940619171811193202950346832939865809812405790276663721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082P08AtanShifted.hi) = q11EdgeS000G005082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (562455979867116703898938289143748287520069075609427406303640871635039630003858081920239016305342962182730928696488840279021481240076759504297765020570919329489068884149847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (562455979867116703898938289143748287520069075609427406303640871635039630003858081920239016305342962182730928696488840279021481240076759504297765020570919329489068884149847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082P08AtanShifted.lo) = q11EdgeS000G005082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G005082P08AtanValue_exact : atanI q11EdgeS000G005082P08AtanArgument = q11EdgeS000G005082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G005082P08AtanArgument q11EdgeS000G005082P08AtanMagnitude q11EdgeS000G005082P08AtanPositive q11EdgeS000G005082P08AtanValue
    q11EdgeS000G005082P08AtanMagnitude_exact q11EdgeS000G005082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P08AtanArgument = N3.frac (90341803338474851519) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (0 : Int) * 754711006250000000 ≤ (90341803338474851519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90341803338474851519 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G005082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082P08AtanPositive.lo = N3.frac (562455979866789299393779407674301077309518429232268534945909030271646714950680549323132924958718282895888784434327097940619171811193202950346832939865809812405790276663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9a3788bc6b33d8f
  have hBridge10 : q11EdgeS000G005082P08AtanPositive.hi = N3.frac (562455979867116703898938289143748287520069075609427406303640871635039630003858081920239016305342962182730928696488840279021481240076759504297765020570919329489068884149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba983c60fcdbc924
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1717923773486 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (562455979866789299393779407674301077309518429232268534945909030271646714950680549323132924958718282895888784434327097940619171811193202950346832939865809812405790276663721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 67766353001535504751993598993139255109074431319434308269660663721453995718155299372309361742489123557184854829274798139515330094130680185262002828176465742201263275114496 rfl
  have hInt13 : (562455979866789299393779407674301077309518429232268534945909030271646714950680549323132924958718282895888784434327097940619171811193202950346832939865809812405790276663721 : Int) * 1099511627776 < ((1717923773486 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 292218705427863202608221561879905676071586313221605372985893192909137671418193737064987760593498065795504819698376430860997832310921584292489910075298734257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G005082P08AtanPositive.lo) = N3.frac (1717923773486) 1099511627776 := root129_rdn_cert (1717923773486 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1717923773488 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (562455979867116703898938289143748287520069075609427406303640871635039630003858081920239016305342962182730928696488840279021481240076759504297765020570919329489068884149847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 67766354980574351367123347624683211367321559477114727784057975475784795537225546427261205416258790652170983390643444448394344683820911796003656893286207210190240871350271 rfl
  have hInt17 : (562455979867116703898938289143748287520069075609427406303640871635039630003858081920239016305342962182730928696488840279021481240076759504297765020570919329489068884149847 : Int) * 1099511627776 ≤ (1717923773488 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 292218703448824355993091813248361719813339185063924953471495881154806871599123490010035916919728398700518691137007784552118817721231352681748256010188992789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G005082P08AtanPositive.hi) = N3.frac (1717923773488) 1099511627776 := root129_rup_cert (1717923773488 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G005082P08AtanValue.lo = N3.frac (858961886743) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G005082P08AtanValue.hi = N3.frac (107370235843) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717923773486 : Int) * 549755813888 = (858961886743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G005082P08AtanPositive.lo) = q11EdgeS000G005082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717923773488 : Int) * 68719476736 = (107370235843 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G005082P08AtanPositive.hi) = q11EdgeS000G005082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G005082P08 : EV := ⟨⟨((-1070082516869 : Rat) / 1099511627776), ((-1070082514889 : Rat) / 1099511627776)⟩, ⟨((319534089283 : Rat) / 2199023255552), ((319534092707 : Rat) / 2199023255552)⟩, ⟨((858961886743 : Rat) / 549755813888), ((107370235843 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G005082P08AtU_exact : edge q11EdgeS000G005082P08U q11EdgeS000G005082Y = q11EdgeS000G005082P08 := by
  refine q11Edge082_exact q11EdgeS000G005082P08U q11EdgeS000G005082Y q11EdgeS000G005082P08LogArgument q11EdgeS000G005082P08AtanArgument q11EdgeS000G005082P08LogValue q11EdgeS000G005082P08AtanValue q11EdgeS000G005082P08
    q11EdgeS000G005082P08LogArgument_exact q11EdgeS000G005082P08AtanArgument_exact q11EdgeS000G005082P08LogValue_exact q11EdgeS000G005082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P08U = N3.frac (90341803338474851519) (78126390273907405000) := rfl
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
  have hInt18 : (0 : Int) * 78126390273907405000 ≤ (90341803338474851519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90341803338474851519 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G005082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15625278054781481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15625278054781480 rfl
  have hInt22 : (0 : Int) * 15625278054781481 ≤ (150942201250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150942201250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G005082P08LogValue.lo = N3.frac (319534089283) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G005082P08LogValue.hi = N3.frac (319534092707) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319534089283 : Int) * (2199023255552 : Int) = (319534089283 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P08LogValue.lo) = N3.frac (319534089283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319534092707 : Int) * (2199023255552 : Int) = (319534092707 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P08LogValue.hi) = N3.frac (319534092707) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G005082P08AtanValue.lo = N3.frac (858961886743) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G005082P08AtanValue.hi = N3.frac (107370235843) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319534089283 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879489166269 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879489166269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (90341803338474851519 : Int) * (-1879489166269 : Int) * (171801749084653970742900162560000 : Int) = (-169796440635868059491468878212611 : Int) * 78126390273907405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P08LogValue.lo) - (1 : Rat))) = N3.frac (-169796440635868059491468878212611) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (536880465889543658571563008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (150942201250000 : Int) * (858961886743 : Int) * (536880465889543658571563008 : Int) = (8103349873427600814296875 : Int) * 15625278054781481 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G005082Y * q11EdgeS000G005082P08AtanValue.lo) = N3.frac (8103349873427600814296875) (536880465889543658571563008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (536880465889543658571563008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171801749084653970742900162560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-169796440635868059491468878212611 : Int) * 536880465889543658571563008 + (8103349873427600814296875 : Int) * 171801749084653970742900162560000) * (171801749084653970742900162560000 : Int) = (-167203368676371227230893878212611 : Int) * 171801749084653970742900162560000 * 536880465889543658571563008 := rfl
  have hBridge57 : ((q11EdgeS000G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P08AtanValue.lo)) = N3.frac (-167203368676371227230893878212611) (171801749084653970742900162560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319534092707 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879489162845 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879489162845) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34360349816930794148580032512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (90341803338474851519 : Int) * (-1879489162845 : Int) * (34360349816930794148580032512000 : Int) = (-33959288065307544972106197322311 : Int) * 78126390273907405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P08LogValue.hi) - (1 : Rat))) = N3.frac (-33959288065307544972106197322311) (34360349816930794148580032512000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67110058236192957321445376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (150942201250000 : Int) * (107370235843 : Int) * (67110058236192957321445376 : Int) = (1012918734179629337734375 : Int) * 15625278054781481 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G005082Y * q11EdgeS000G005082P08AtanValue.hi) = N3.frac (1012918734179629337734375) (67110058236192957321445376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34360349816930794148580032512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67110058236192957321445376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34360349816930794148580032512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-33959288065307544972106197322311 : Int) * 67110058236192957321445376 + (1012918734179629337734375 : Int) * 34360349816930794148580032512000) * (34360349816930794148580032512000 : Int) = (-33440673673407574751186197322311 : Int) * 34360349816930794148580032512000 * 67110058236192957321445376 := rfl
  have hBridge77 : ((q11EdgeS000G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P08AtanValue.hi)) = N3.frac (-33440673673407574751186197322311) (34360349816930794148580032512000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171801749084653970742900162560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1070082516869 : Int) * 171801749084653970742900162560000 ≤ (-167203368676371227230893878212611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15359355026390635532620203556864 rfl
  have hInt80 : (-167203368676371227230893878212611 : Int) * 1099511627776 < ((-1070082516869 : Int)+1) * 171801749084653970742900162560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156442394058263335210279959003135 rfl
  have hBridge81 : (rdn ((q11EdgeS000G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P08AtanValue.lo))) = N3.frac (-1070082516869) 1099511627776 := root129_rdn_cert (-1070082516869 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34360349816930794148580032512000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1070082514889 : Int)-1) * 34360349816930794148580032512000 < (-33440673673407574751186197322311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27063384232283508161223971569663 rfl
  have hInt84 : (-33440673673407574751186197322311 : Int) * 1099511627776 ≤ (-1070082514889 : Int) * 34360349816930794148580032512000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7296965584647285987356060942336 rfl
  have hBridge85 : (rup ((q11EdgeS000G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P08AtanValue.hi))) = N3.frac (-1070082514889) 1099511627776 := root129_rup_cert (-1070082514889 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G005082P08.g.lo = N3.frac (-1070082516869) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1070082516869 : Int) * 1099511627776 = (-1070082516869 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P08AtanValue.lo))) = q11EdgeS000G005082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G005082P08.g.hi = N3.frac (-1070082514889) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1070082514889 : Int) * 1099511627776 = (-1070082514889 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P08AtanValue.hi))) = q11EdgeS000G005082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G005082P08.l.lo = N3.frac (319534089283) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319534089283 : Int) * 2199023255552 = (319534089283 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P08LogValue.lo) = q11EdgeS000G005082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G005082P08.l.hi = N3.frac (319534092707) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319534092707 : Int) * 2199023255552 = (319534092707 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P08LogValue.hi) = q11EdgeS000G005082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G005082P08.a.lo = N3.frac (858961886743) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (858961886743 : Int) * 549755813888 = (858961886743 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G005082P08AtanValue.lo = q11EdgeS000G005082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G005082P08.a.hi = N3.frac (107370235843) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (107370235843 : Int) * 68719476736 = (107370235843 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G005082P08AtanValue.hi = q11EdgeS000G005082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G005082P08_exact : edge (q11EdgeS000G005082X - pinnedEdge 8) q11EdgeS000G005082Y = q11EdgeS000G005082P08 := by
  rw [q11EdgeS000G005082P08U_exact]
  exact q11EdgeS000G005082P08AtU_exact

end Li2Lean.P0.Q11Data
end
