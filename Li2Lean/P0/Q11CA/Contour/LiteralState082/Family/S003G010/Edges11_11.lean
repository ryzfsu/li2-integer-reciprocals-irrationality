/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G010.Coordinates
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
def q11EdgeS003G010082F02U : Rat := ((1541538407110413817709 : Rat) / 316027281943320205000)
def q11EdgeS003G010082F02LogArgument : Rat := ((2382121104108688645036187960267076282008681 : Rat) / 99873242932482800886878219161242025000000)
def q11EdgeS003G010082F02AtanArgument : Rat := ((1541538407110413817709 : Rat) / 76029228012500000000)
theorem q11EdgeS003G010082F02U_exact : q11EdgeS003G010082X + frequencyEdge 2 = q11EdgeS003G010082F02U := by
  have hBridge1 : q11EdgeS003G010082X = N3.frac (751470202252113305209) (316027281943320205000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751470202252113305209 : Int) * 2 + (5 : Int) * 316027281943320205000) * (316027281943320205000 : Int) = (1541538407110413817709 : Int) * 316027281943320205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G010082X + frequencyEdge 2) = N3.frac (1541538407110413817709) (316027281943320205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G010082F02U = N3.frac (1541538407110413817709) (316027281943320205000) := rfl
  have hInt9 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1541538407110413817709 : Int) * 316027281943320205000 = (1541538407110413817709 : Int) * 316027281943320205000 := rfl
  have hBridge12 : (q11EdgeS003G010082X + frequencyEdge 2) = q11EdgeS003G010082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G010082F02LogArgument_exact : q11EdgeS003G010082F02U ^ 2 + q11EdgeS003G010082Y ^ 2 = q11EdgeS003G010082F02LogArgument := by
  have hBridge1 : q11EdgeS003G010082F02U = N3.frac (1541538407110413817709) (316027281943320205000) := rfl
  have hInt2 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1541538407110413817709 : Int) * (1541538407110413817709 : Int) * (99873242932482800886878219161242025000000 : Int) = (2376340660596511930336031710267076282008681 : Int) * 316027281943320205000 * 316027281943320205000 := rfl
  have hBridge6 : (q11EdgeS003G010082F02U * q11EdgeS003G010082F02U) = N3.frac (2376340660596511930336031710267076282008681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F02U ^ 2) = (q11EdgeS003G010082F02U * q11EdgeS003G010082F02U) := pow_two q11EdgeS003G010082F02U
  have hBridge8 : (q11EdgeS003G010082F02U ^ 2) = N3.frac (2376340660596511930336031710267076282008681) (99873242932482800886878219161242025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt10 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3994929717299312035475128766449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15205845602500000 : Int) * (15205845602500000 : Int) * (3994929717299312035475128766449681 : Int) = (231217740487068588006250000000000 : Int) * 63205456388664041 * 63205456388664041 := rfl
  have hBridge14 : (q11EdgeS003G010082Y * q11EdgeS003G010082Y) = N3.frac (231217740487068588006250000000000) (3994929717299312035475128766449681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G010082Y ^ 2) = (q11EdgeS003G010082Y * q11EdgeS003G010082Y) := pow_two q11EdgeS003G010082Y
  have hBridge16 : (q11EdgeS003G010082Y ^ 2) = N3.frac (231217740487068588006250000000000) (3994929717299312035475128766449681) := hBridge15.trans hBridge14
  have hInt17 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3994929717299312035475128766449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2376340660596511930336031710267076282008681 : Int) * 3994929717299312035475128766449681 + (231217740487068588006250000000000 : Int) * 99873242932482800886878219161242025000000) * (99873242932482800886878219161242025000000 : Int) = (2382121104108688645036187960267076282008681 : Int) * 99873242932482800886878219161242025000000 * 3994929717299312035475128766449681 := rfl
  have hBridge21 : ((q11EdgeS003G010082F02U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = N3.frac (2382121104108688645036187960267076282008681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G010082F02LogArgument = N3.frac (2382121104108688645036187960267076282008681) (99873242932482800886878219161242025000000) := rfl
  have hInt23 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2382121104108688645036187960267076282008681 : Int) * 99873242932482800886878219161242025000000 = (2382121104108688645036187960267076282008681 : Int) * 99873242932482800886878219161242025000000 := rfl
  have hBridge26 : ((q11EdgeS003G010082F02U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = q11EdgeS003G010082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G010082F02AtanArgument_exact : q11EdgeS003G010082F02U / q11EdgeS003G010082Y = q11EdgeS003G010082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G010082F02U = N3.frac (1541538407110413817709) (316027281943320205000) := rfl
  have hBridge2 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15205845602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1541538407110413817709 : Int) * 63205456388664041 * (76029228012500000000 : Int) = (1541538407110413817709 : Int) * 316027281943320205000 * (15205845602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G010082F02U / q11EdgeS003G010082Y) = N3.frac (1541538407110413817709) (76029228012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G010082F02AtanArgument = N3.frac (1541538407110413817709) (76029228012500000000) := rfl
  have hInt10 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1541538407110413817709 : Int) * 76029228012500000000 = (1541538407110413817709 : Int) * 76029228012500000000 := rfl
  have hBridge13 : (q11EdgeS003G010082F02U / q11EdgeS003G010082Y) = q11EdgeS003G010082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G010082F02LogK : Int := 5
def q11EdgeS003G010082F02LogDown : Rat := ((819529390403 : Rat) / 1099511627776)
def q11EdgeS003G010082F02LogUp : Rat := ((204882347601 : Rat) / 274877906944)
def q11EdgeS003G010082F02LogY : Rat := ((-279982237373 : Rat) / 1919041018179)
theorem q11EdgeS003G010082F02LogK_exact : logRed q11EdgeS003G010082F02LogArgument = q11EdgeS003G010082F02LogK := by
  have hBridge1 : q11EdgeS003G010082F02LogArgument = N3.frac (2382121104108688645036187960267076282008681) (99873242932482800886878219161242025000000) := rfl
  have hInt2 : (99873242932482800886878219161242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (40770885600825431423626682516872726261721 : Int) * 2382121104108688645036187960267076282008681 + (-972444512376393365894653041820072725883920 : Int) * 99873242932482800886878219161242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G010082F02LogArgument.num = (2382121104108688645036187960267076282008681 : Int) ∧ q11EdgeS003G010082F02LogArgument.den = (99873242932482800886878219161242025000000 : Nat) := N3.canonical hInt2 (40770885600825431423626682516872726261721) (-972444512376393365894653041820072725883920) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2382121104108688645036187960267076282008681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2382121104108688645036187960267076282008681 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2382121104108688645036187960267076282008681 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99873242932482800886878219161242025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99873242932482800886878219161242025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99873242932482800886878219161242025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1597971886919724814190051506579872400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2382121104108688645036187960267076282008681 : Int) * 1 * (1597971886919724814190051506579872400000000 : Int) = (2382121104108688645036187960267076282008681 : Int) * 99873242932482800886878219161242025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G010082F02LogArgument / pow2z (4 : Int)) = N3.frac (2382121104108688645036187960267076282008681) (1597971886919724814190051506579872400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1597971886919724814190051506579872400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1597971886919724814190051506579872399999999 rfl
  have hInt41 : (4 : Int) * 1597971886919724814190051506579872400000000 < (2382121104108688645036187960267076282008681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754475764647166678348357854481739246026042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G010082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G010082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G010082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2382121104108688645036187960267076282008681 : Int) - (Nat.log2 99873242932482800886878219161242025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G010082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G010082F02LogDown_exact : rdn (q11EdgeS003G010082F02LogArgument / pow2z q11EdgeS003G010082F02LogK) = q11EdgeS003G010082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G010082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G010082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F02LogArgument = N3.frac (2382121104108688645036187960267076282008681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3195943773839449628380103013159744800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2382121104108688645036187960267076282008681 : Int) * 1 * (3195943773839449628380103013159744800000000 : Int) = (2382121104108688645036187960267076282008681 : Int) * 99873242932482800886878219161242025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F02LogArgument / pow2z q11EdgeS003G010082F02LogK) = N3.frac (2382121104108688645036187960267076282008681) (3195943773839449628380103013159744800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3195943773839449628380103013159744800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819529390403 : Int) * 3195943773839449628380103013159744800000000 ≤ (2382121104108688645036187960267076282008681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1199160989136175869997111728677714872723456 rfl
  have hInt18 : (2382121104108688645036187960267076282008681 : Int) * 1099511627776 < ((819529390403 : Int)+1) * 3195943773839449628380103013159744800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1996782784703273758382991284482029927276543 rfl
  have hBridge19 : (rdn (q11EdgeS003G010082F02LogArgument / pow2z q11EdgeS003G010082F02LogK)) = N3.frac (819529390403) 1099511627776 := root129_rdn_cert (819529390403 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082F02LogDown = N3.frac (819529390403) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819529390403 : Int) * 1099511627776 = (819529390403 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G010082F02LogArgument / pow2z q11EdgeS003G010082F02LogK)) = q11EdgeS003G010082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082F02LogUp_exact : rup (q11EdgeS003G010082F02LogArgument / pow2z q11EdgeS003G010082F02LogK) = q11EdgeS003G010082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G010082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G010082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F02LogArgument = N3.frac (2382121104108688645036187960267076282008681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3195943773839449628380103013159744800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2382121104108688645036187960267076282008681 : Int) * 1 * (3195943773839449628380103013159744800000000 : Int) = (2382121104108688645036187960267076282008681 : Int) * 99873242932482800886878219161242025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F02LogArgument / pow2z q11EdgeS003G010082F02LogK) = N3.frac (2382121104108688645036187960267076282008681) (3195943773839449628380103013159744800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3195943773839449628380103013159744800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819529390404 : Int)-1) * 3195943773839449628380103013159744800000000 < (2382121104108688645036187960267076282008681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1199160989136175869997111728677714872723455 rfl
  have hInt18 : (2382121104108688645036187960267076282008681 : Int) * 1099511627776 ≤ (819529390404 : Int) * 3195943773839449628380103013159744800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1996782784703273758382991284482029927276544 rfl
  have hBridge19 : (rup (q11EdgeS003G010082F02LogArgument / pow2z q11EdgeS003G010082F02LogK)) = N3.frac (819529390404) 1099511627776 := root129_rup_cert (819529390404 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082F02LogUp = N3.frac (204882347601) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819529390404 : Int) * 274877906944 = (204882347601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G010082F02LogArgument / pow2z q11EdgeS003G010082F02LogK)) = q11EdgeS003G010082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082F02LogY_exact : logCoordinate q11EdgeS003G010082F02LogDown = q11EdgeS003G010082F02LogY := by
  have hBridge1 : q11EdgeS003G010082F02LogDown = N3.frac (819529390403) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819529390403 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-279982237373 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G010082F02LogDown - (1 : Rat)) = N3.frac (-279982237373) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819529390403 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1919041018179 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G010082F02LogDown + (1 : Rat)) = N3.frac (1919041018179) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-279982237373 : Int) * 1099511627776 * (1919041018179 : Int) = (-279982237373 : Int) * 1099511627776 * (1919041018179 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G010082F02LogDown - (1 : Rat)) / (q11EdgeS003G010082F02LogDown + (1 : Rat))) = N3.frac (-279982237373) (1919041018179) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G010082F02LogDown = ((q11EdgeS003G010082F02LogDown - (1 : Rat)) / (q11EdgeS003G010082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G010082F02LogDown = N3.frac (-279982237373) (1919041018179) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G010082F02LogY = N3.frac (-279982237373) (1919041018179) := rfl
  have hInt23 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-279982237373 : Int) * 1919041018179 = (-279982237373 : Int) * 1919041018179 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G010082F02LogDown = q11EdgeS003G010082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G010082F02LogH0 : Rat := ((87557288303736958839983465381192378732522641144470004940563815853247079291961705614799572767671812974691180649470504167965604 : Rat) / 86932476253156019428093625492728583507659954451401234519050224252646488510069340304335346940668820880362606868901514469645795)
def q11EdgeS003G010082F02LogH1 : Rat := ((7970552700519397797980307422939066205418852355662092566592390969301720877490267483150897097989260921 : Rat) / 23605518021114799174363616083433404582575360033205087795218816100784672935200908181954646393672585995)
def q11EdgeS003G010082F02LogH2 : Rat := ((1301781147704899713229073239608727852168057019673346059056644814457311500064 : Rat) / 6409807991923456406162426360661281499415608732585185660053183187006042238195)
def q11EdgeS003G010082F02LogH3 : Rat := ((50566490262274671852296432576633123313172444949965 : Rat) / 348101985786334322124130130634766267252911289864479)
def q11EdgeS003G010082F02LogH4 : Rat := ((1526496785303257087211356 : Rat) / 13503300907996141031078817)
def q11EdgeS003G010082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082F02LogP1 : Rat := ((78390053244390917941129 : Rat) / 3682718429453493008476041)
def q11EdgeS003G010082F02LogP2 : Rat := ((6145000447658443079974427151781648536309794641 : Rat) / 13562415030636402160680394700055828594269271033681)
def q11EdgeS003G010082F02LogP3 : Rat := ((481706912278751379088574116484399938775565146816675586724376517689689 : Rat) / 49946555781221738229837088524633362333108639474689758390024804054592536921)
def q11EdgeS003G010082F02LogP4 : Rat := ((37761030501722465850967370482100544074151293868863033930805800203164639933292563871592318881 : Rat) / 183939101463232201358677527922857698046041766492507177625081683902218230663903180638607634236409761)
def q11EdgeS003G010082F02LogP5 : Rat := ((2960089191593093596066946657237160774355910323328301928886512667894429212932245141076330001113705098391811353156649 : Rat) / 677395918855761190348781497345937014345402242478451178070521227942699910468072781592223482654562240626202131445985827036201)
def q11EdgeS003G010082F02LogP6 : Rat := ((232041549337128676150699155613439136596444699809175615302189686158500790276377777180881905466942995032119094621641599845748320742096916721 : Rat) / 2494658434406694641691725848919041734184027495785411605014567016616319401344879278793541204424834496060844004086369095094413263931922055470748160241)
theorem q11EdgeS003G010082F02LogH6_exact : hsum (q11EdgeS003G010082F02LogY ^ 2) 6 0 = q11EdgeS003G010082F02LogH6 := by
  have hBridge1 : q11EdgeS003G010082F02LogY = N3.frac (-279982237373) (1919041018179) := rfl
  have hInt2 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279982237373 : Int) * (-279982237373 : Int) * (3682718429453493008476041 : Int) = (78390053244390917941129 : Int) * 1919041018179 * 1919041018179 := rfl
  have hBridge6 : (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) = N3.frac (78390053244390917941129) (3682718429453493008476041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F02LogY ^ 2) = (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) := pow_two q11EdgeS003G010082F02LogY
  have hBridge8 : (q11EdgeS003G010082F02LogY ^ 2) = N3.frac (78390053244390917941129) (3682718429453493008476041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G010082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G010082F02LogH5_exact : hsum (q11EdgeS003G010082F02LogY ^ 2) 5 1 = q11EdgeS003G010082F02LogH5 := by
  have hBridge1 : q11EdgeS003G010082F02LogY = N3.frac (-279982237373) (1919041018179) := rfl
  have hInt2 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279982237373 : Int) * (-279982237373 : Int) * (3682718429453493008476041 : Int) = (78390053244390917941129 : Int) * 1919041018179 * 1919041018179 := rfl
  have hBridge6 : (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) = N3.frac (78390053244390917941129) (3682718429453493008476041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F02LogY ^ 2) = (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) := pow_two q11EdgeS003G010082F02LogY
  have hBridge8 : (q11EdgeS003G010082F02LogY ^ 2) = N3.frac (78390053244390917941129) (3682718429453493008476041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78390053244390917941129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3682718429453493008476041 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G010082F02LogY ^ 2) * q11EdgeS003G010082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082F02LogY ^ 2) * q11EdgeS003G010082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082F02LogY ^ 2) * q11EdgeS003G010082F02LogH6)) = q11EdgeS003G010082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F02LogY ^ 2) 5 0 q11EdgeS003G010082F02LogH6 q11EdgeS003G010082F02LogH5 q11EdgeS003G010082F02LogH6_exact hBridge32
theorem q11EdgeS003G010082F02LogH4_exact : hsum (q11EdgeS003G010082F02LogY ^ 2) 4 2 = q11EdgeS003G010082F02LogH4 := by
  have hBridge1 : q11EdgeS003G010082F02LogY = N3.frac (-279982237373) (1919041018179) := rfl
  have hInt2 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279982237373 : Int) * (-279982237373 : Int) * (3682718429453493008476041 : Int) = (78390053244390917941129 : Int) * 1919041018179 * 1919041018179 := rfl
  have hBridge6 : (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) = N3.frac (78390053244390917941129) (3682718429453493008476041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F02LogY ^ 2) = (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) := pow_two q11EdgeS003G010082F02LogY
  have hBridge8 : (q11EdgeS003G010082F02LogY ^ 2) = N3.frac (78390053244390917941129) (3682718429453493008476041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F02LogH4 = N3.frac (1526496785303257087211356) (13503300907996141031078817) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40509902723988423093236451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78390053244390917941129 : Int) * (1 : Int) * (40509902723988423093236451 : Int) = (78390053244390917941129 : Int) * 3682718429453493008476041 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G010082F02LogY ^ 2) * q11EdgeS003G010082F02LogH5) = N3.frac (78390053244390917941129) (40509902723988423093236451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40509902723988423093236451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13503300907996141031078817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40509902723988423093236451 + (78390053244390917941129 : Int) * 9) * (13503300907996141031078817 : Int) = (1526496785303257087211356 : Int) * 9 * 40509902723988423093236451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082F02LogY ^ 2) * q11EdgeS003G010082F02LogH5)) = N3.frac (1526496785303257087211356) (13503300907996141031078817) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13503300907996141031078817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13503300907996141031078817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1526496785303257087211356 : Int) * 13503300907996141031078817 = (1526496785303257087211356 : Int) * 13503300907996141031078817 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082F02LogY ^ 2) * q11EdgeS003G010082F02LogH5)) = q11EdgeS003G010082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F02LogY ^ 2) 4 1 q11EdgeS003G010082F02LogH5 q11EdgeS003G010082F02LogH4 q11EdgeS003G010082F02LogH5_exact hBridge32
theorem q11EdgeS003G010082F02LogH3_exact : hsum (q11EdgeS003G010082F02LogY ^ 2) 3 3 = q11EdgeS003G010082F02LogH3 := by
  have hBridge1 : q11EdgeS003G010082F02LogY = N3.frac (-279982237373) (1919041018179) := rfl
  have hInt2 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279982237373 : Int) * (-279982237373 : Int) * (3682718429453493008476041 : Int) = (78390053244390917941129 : Int) * 1919041018179 * 1919041018179 := rfl
  have hBridge6 : (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) = N3.frac (78390053244390917941129) (3682718429453493008476041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F02LogY ^ 2) = (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) := pow_two q11EdgeS003G010082F02LogY
  have hBridge8 : (q11EdgeS003G010082F02LogY ^ 2) = N3.frac (78390053244390917941129) (3682718429453493008476041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F02LogH3 = N3.frac (50566490262274671852296432576633123313172444949965) (348101985786334322124130130634766267252911289864479) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F02LogH4 = N3.frac (1526496785303257087211356) (13503300907996141031078817) := rfl
  have hInt19 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13503300907996141031078817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49728855112333474589161447233538038178987327123497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78390053244390917941129 : Int) * (1526496785303257087211356 : Int) * (49728855112333474589161447233538038178987327123497 : Int) = (119662164277313894733569334727869304883588260924 : Int) * 3682718429453493008476041 * 13503300907996141031078817 := rfl
  have hBridge23 : ((q11EdgeS003G010082F02LogY ^ 2) * q11EdgeS003G010082F02LogH4) = N3.frac (119662164277313894733569334727869304883588260924) (49728855112333474589161447233538038178987327123497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49728855112333474589161447233538038178987327123497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (348101985786334322124130130634766267252911289864479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49728855112333474589161447233538038178987327123497 + (119662164277313894733569334727869304883588260924 : Int) * 7) * (348101985786334322124130130634766267252911289864479 : Int) = (50566490262274671852296432576633123313172444949965 : Int) * 7 * 49728855112333474589161447233538038178987327123497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082F02LogY ^ 2) * q11EdgeS003G010082F02LogH4)) = N3.frac (50566490262274671852296432576633123313172444949965) (348101985786334322124130130634766267252911289864479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (348101985786334322124130130634766267252911289864479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (348101985786334322124130130634766267252911289864479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50566490262274671852296432576633123313172444949965 : Int) * 348101985786334322124130130634766267252911289864479 = (50566490262274671852296432576633123313172444949965 : Int) * 348101985786334322124130130634766267252911289864479 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082F02LogY ^ 2) * q11EdgeS003G010082F02LogH4)) = q11EdgeS003G010082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F02LogY ^ 2) 3 2 q11EdgeS003G010082F02LogH4 q11EdgeS003G010082F02LogH3 q11EdgeS003G010082F02LogH4_exact hBridge32
theorem q11EdgeS003G010082F02LogH2_exact : hsum (q11EdgeS003G010082F02LogY ^ 2) 2 4 = q11EdgeS003G010082F02LogH2 := by
  have hBridge1 : q11EdgeS003G010082F02LogY = N3.frac (-279982237373) (1919041018179) := rfl
  have hInt2 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279982237373 : Int) * (-279982237373 : Int) * (3682718429453493008476041 : Int) = (78390053244390917941129 : Int) * 1919041018179 * 1919041018179 := rfl
  have hBridge6 : (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) = N3.frac (78390053244390917941129) (3682718429453493008476041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F02LogY ^ 2) = (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) := pow_two q11EdgeS003G010082F02LogY
  have hBridge8 : (q11EdgeS003G010082F02LogY ^ 2) = N3.frac (78390053244390917941129) (3682718429453493008476041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F02LogH2 = N3.frac (1301781147704899713229073239608727852168057019673346059056644814457311500064) (6409807991923456406162426360661281499415608732585185660053183187006042238195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F02LogH3 = N3.frac (50566490262274671852296432576633123313172444949965) (348101985786334322124130130634766267252911289864479) := rfl
  have hInt19 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (348101985786334322124130130634766267252911289864479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1281961598384691281232485272132256299883121746517037132010636637401208447639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78390053244390917941129 : Int) * (50566490262274671852296432576633123313172444949965 : Int) * (1281961598384691281232485272132256299883121746517037132010636637401208447639 : Int) = (3963909864041686399317593495294310456987054631261785409201635411220610485 : Int) * 3682718429453493008476041 * 348101985786334322124130130634766267252911289864479 := rfl
  have hBridge23 : ((q11EdgeS003G010082F02LogY ^ 2) * q11EdgeS003G010082F02LogH3) = N3.frac (3963909864041686399317593495294310456987054631261785409201635411220610485) (1281961598384691281232485272132256299883121746517037132010636637401208447639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1281961598384691281232485272132256299883121746517037132010636637401208447639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6409807991923456406162426360661281499415608732585185660053183187006042238195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1281961598384691281232485272132256299883121746517037132010636637401208447639 + (3963909864041686399317593495294310456987054631261785409201635411220610485 : Int) * 5) * (6409807991923456406162426360661281499415608732585185660053183187006042238195 : Int) = (1301781147704899713229073239608727852168057019673346059056644814457311500064 : Int) * 5 * 1281961598384691281232485272132256299883121746517037132010636637401208447639 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082F02LogY ^ 2) * q11EdgeS003G010082F02LogH3)) = N3.frac (1301781147704899713229073239608727852168057019673346059056644814457311500064) (6409807991923456406162426360661281499415608732585185660053183187006042238195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6409807991923456406162426360661281499415608732585185660053183187006042238195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6409807991923456406162426360661281499415608732585185660053183187006042238195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1301781147704899713229073239608727852168057019673346059056644814457311500064 : Int) * 6409807991923456406162426360661281499415608732585185660053183187006042238195 = (1301781147704899713229073239608727852168057019673346059056644814457311500064 : Int) * 6409807991923456406162426360661281499415608732585185660053183187006042238195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082F02LogY ^ 2) * q11EdgeS003G010082F02LogH3)) = q11EdgeS003G010082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F02LogY ^ 2) 2 3 q11EdgeS003G010082F02LogH3 q11EdgeS003G010082F02LogH2 q11EdgeS003G010082F02LogH3_exact hBridge32
theorem q11EdgeS003G010082F02LogH1_exact : hsum (q11EdgeS003G010082F02LogY ^ 2) 1 5 = q11EdgeS003G010082F02LogH1 := by
  have hBridge1 : q11EdgeS003G010082F02LogY = N3.frac (-279982237373) (1919041018179) := rfl
  have hInt2 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279982237373 : Int) * (-279982237373 : Int) * (3682718429453493008476041 : Int) = (78390053244390917941129 : Int) * 1919041018179 * 1919041018179 := rfl
  have hBridge6 : (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) = N3.frac (78390053244390917941129) (3682718429453493008476041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F02LogY ^ 2) = (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) := pow_two q11EdgeS003G010082F02LogY
  have hBridge8 : (q11EdgeS003G010082F02LogY ^ 2) = N3.frac (78390053244390917941129) (3682718429453493008476041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F02LogH1 = N3.frac (7970552700519397797980307422939066205418852355662092566592390969301720877490267483150897097989260921) (23605518021114799174363616083433404582575360033205087795218816100784672935200908181954646393672585995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F02LogH2 = N3.frac (1301781147704899713229073239608727852168057019673346059056644814457311500064) (6409807991923456406162426360661281499415608732585185660053183187006042238195) := rfl
  have hInt19 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6409807991923456406162426360661281499415608732585185660053183187006042238195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23605518021114799174363616083433404582575360033205087795218816100784672935200908181954646393672585995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78390053244390917941129 : Int) * (1301781147704899713229073239608727852168057019673346059056644814457311500064 : Int) * (23605518021114799174363616083433404582575360033205087795218816100784672935200908181954646393672585995 : Int) = (102046693481131406525768728461264677893732344593729968186118935706829899089964755832681633431732256 : Int) * 3682718429453493008476041 * 6409807991923456406162426360661281499415608732585185660053183187006042238195 := rfl
  have hBridge23 : ((q11EdgeS003G010082F02LogY ^ 2) * q11EdgeS003G010082F02LogH2) = N3.frac (102046693481131406525768728461264677893732344593729968186118935706829899089964755832681633431732256) (23605518021114799174363616083433404582575360033205087795218816100784672935200908181954646393672585995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23605518021114799174363616083433404582575360033205087795218816100784672935200908181954646393672585995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23605518021114799174363616083433404582575360033205087795218816100784672935200908181954646393672585995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23605518021114799174363616083433404582575360033205087795218816100784672935200908181954646393672585995 + (102046693481131406525768728461264677893732344593729968186118935706829899089964755832681633431732256 : Int) * 3) * (23605518021114799174363616083433404582575360033205087795218816100784672935200908181954646393672585995 : Int) = (7970552700519397797980307422939066205418852355662092566592390969301720877490267483150897097989260921 : Int) * 3 * 23605518021114799174363616083433404582575360033205087795218816100784672935200908181954646393672585995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082F02LogY ^ 2) * q11EdgeS003G010082F02LogH2)) = N3.frac (7970552700519397797980307422939066205418852355662092566592390969301720877490267483150897097989260921) (23605518021114799174363616083433404582575360033205087795218816100784672935200908181954646393672585995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23605518021114799174363616083433404582575360033205087795218816100784672935200908181954646393672585995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23605518021114799174363616083433404582575360033205087795218816100784672935200908181954646393672585995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7970552700519397797980307422939066205418852355662092566592390969301720877490267483150897097989260921 : Int) * 23605518021114799174363616083433404582575360033205087795218816100784672935200908181954646393672585995 = (7970552700519397797980307422939066205418852355662092566592390969301720877490267483150897097989260921 : Int) * 23605518021114799174363616083433404582575360033205087795218816100784672935200908181954646393672585995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082F02LogY ^ 2) * q11EdgeS003G010082F02LogH2)) = q11EdgeS003G010082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F02LogY ^ 2) 1 4 q11EdgeS003G010082F02LogH2 q11EdgeS003G010082F02LogH1 q11EdgeS003G010082F02LogH2_exact hBridge32
theorem q11EdgeS003G010082F02LogH0_exact : hsum (q11EdgeS003G010082F02LogY ^ 2) 0 6 = q11EdgeS003G010082F02LogH0 := by
  have hBridge1 : q11EdgeS003G010082F02LogY = N3.frac (-279982237373) (1919041018179) := rfl
  have hInt2 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279982237373 : Int) * (-279982237373 : Int) * (3682718429453493008476041 : Int) = (78390053244390917941129 : Int) * 1919041018179 * 1919041018179 := rfl
  have hBridge6 : (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) = N3.frac (78390053244390917941129) (3682718429453493008476041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F02LogY ^ 2) = (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) := pow_two q11EdgeS003G010082F02LogY
  have hBridge8 : (q11EdgeS003G010082F02LogY ^ 2) = N3.frac (78390053244390917941129) (3682718429453493008476041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F02LogH0 = N3.frac (87557288303736958839983465381192378732522641144470004940563815853247079291961705614799572767671812974691180649470504167965604) (86932476253156019428093625492728583507659954451401234519050224252646488510069340304335346940668820880362606868901514469645795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F02LogH1 = N3.frac (7970552700519397797980307422939066205418852355662092566592390969301720877490267483150897097989260921) (23605518021114799174363616083433404582575360033205087795218816100784672935200908181954646393672585995) := rfl
  have hInt19 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23605518021114799174363616083433404582575360033205087795218816100784672935200908181954646393672585995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86932476253156019428093625492728583507659954451401234519050224252646488510069340304335346940668820880362606868901514469645795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78390053244390917941129 : Int) * (7970552700519397797980307422939066205418852355662092566592390969301720877490267483150897097989260921 : Int) * (86932476253156019428093625492728583507659954451401234519050224252646488510069340304335346940668820880362606868901514469645795 : Int) = (624812050580939411889839888463795224862686693068770421513591600600590781892365310464225827002992094328573780568989698319809 : Int) * 3682718429453493008476041 * 23605518021114799174363616083433404582575360033205087795218816100784672935200908181954646393672585995 := rfl
  have hBridge23 : ((q11EdgeS003G010082F02LogY ^ 2) * q11EdgeS003G010082F02LogH1) = N3.frac (624812050580939411889839888463795224862686693068770421513591600600590781892365310464225827002992094328573780568989698319809) (86932476253156019428093625492728583507659954451401234519050224252646488510069340304335346940668820880362606868901514469645795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86932476253156019428093625492728583507659954451401234519050224252646488510069340304335346940668820880362606868901514469645795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86932476253156019428093625492728583507659954451401234519050224252646488510069340304335346940668820880362606868901514469645795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86932476253156019428093625492728583507659954451401234519050224252646488510069340304335346940668820880362606868901514469645795 + (624812050580939411889839888463795224862686693068770421513591600600590781892365310464225827002992094328573780568989698319809 : Int) * 1) * (86932476253156019428093625492728583507659954451401234519050224252646488510069340304335346940668820880362606868901514469645795 : Int) = (87557288303736958839983465381192378732522641144470004940563815853247079291961705614799572767671812974691180649470504167965604 : Int) * 1 * 86932476253156019428093625492728583507659954451401234519050224252646488510069340304335346940668820880362606868901514469645795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082F02LogY ^ 2) * q11EdgeS003G010082F02LogH1)) = N3.frac (87557288303736958839983465381192378732522641144470004940563815853247079291961705614799572767671812974691180649470504167965604) (86932476253156019428093625492728583507659954451401234519050224252646488510069340304335346940668820880362606868901514469645795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86932476253156019428093625492728583507659954451401234519050224252646488510069340304335346940668820880362606868901514469645795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86932476253156019428093625492728583507659954451401234519050224252646488510069340304335346940668820880362606868901514469645795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87557288303736958839983465381192378732522641144470004940563815853247079291961705614799572767671812974691180649470504167965604 : Int) * 86932476253156019428093625492728583507659954451401234519050224252646488510069340304335346940668820880362606868901514469645795 = (87557288303736958839983465381192378732522641144470004940563815853247079291961705614799572767671812974691180649470504167965604 : Int) * 86932476253156019428093625492728583507659954451401234519050224252646488510069340304335346940668820880362606868901514469645795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082F02LogY ^ 2) * q11EdgeS003G010082F02LogH1)) = q11EdgeS003G010082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F02LogY ^ 2) 0 5 q11EdgeS003G010082F02LogH1 q11EdgeS003G010082F02LogH0 q11EdgeS003G010082F02LogH1_exact hBridge32
theorem q11EdgeS003G010082F02LogP0_exact : (q11EdgeS003G010082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G010082F02LogP0 := by
  have hBridge1 : q11EdgeS003G010082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G010082F02LogP1_exact : (q11EdgeS003G010082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G010082F02LogP1 := by
  have hBridge1 : q11EdgeS003G010082F02LogP1 = N3.frac (78390053244390917941129) (3682718429453493008476041) := rfl
  have hBridge2 : q11EdgeS003G010082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082F02LogY = N3.frac (-279982237373) (1919041018179) := rfl
  have hInt4 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-279982237373 : Int) * (-279982237373 : Int) * (3682718429453493008476041 : Int) = (78390053244390917941129 : Int) * 1919041018179 * 1919041018179 := rfl
  have hBridge8 : (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) = N3.frac (78390053244390917941129) (3682718429453493008476041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F02LogY ^ 2) = (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) := pow_two q11EdgeS003G010082F02LogY
  have hBridge10 : (q11EdgeS003G010082F02LogY ^ 2) = N3.frac (78390053244390917941129) (3682718429453493008476041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78390053244390917941129 : Int) * (3682718429453493008476041 : Int) = (78390053244390917941129 : Int) * 1 * 3682718429453493008476041 := rfl
  have hBridge15 : (q11EdgeS003G010082F02LogP0 * (q11EdgeS003G010082F02LogY ^ 2)) = N3.frac (78390053244390917941129) (3682718429453493008476041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78390053244390917941129 : Int) * 3682718429453493008476041 = (78390053244390917941129 : Int) * 3682718429453493008476041 := rfl
  have hBridge19 : (q11EdgeS003G010082F02LogP0 * (q11EdgeS003G010082F02LogY ^ 2)) = q11EdgeS003G010082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F02LogY ^ 2) 0 q11EdgeS003G010082F02LogP0 q11EdgeS003G010082F02LogP1 q11EdgeS003G010082F02LogP0_exact hBridge19
theorem q11EdgeS003G010082F02LogP2_exact : (q11EdgeS003G010082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G010082F02LogP2 := by
  have hBridge1 : q11EdgeS003G010082F02LogP2 = N3.frac (6145000447658443079974427151781648536309794641) (13562415030636402160680394700055828594269271033681) := rfl
  have hBridge2 : q11EdgeS003G010082F02LogP1 = N3.frac (78390053244390917941129) (3682718429453493008476041) := rfl
  have hBridge3 : q11EdgeS003G010082F02LogY = N3.frac (-279982237373) (1919041018179) := rfl
  have hInt4 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-279982237373 : Int) * (-279982237373 : Int) * (3682718429453493008476041 : Int) = (78390053244390917941129 : Int) * 1919041018179 * 1919041018179 := rfl
  have hBridge8 : (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) = N3.frac (78390053244390917941129) (3682718429453493008476041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F02LogY ^ 2) = (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) := pow_two q11EdgeS003G010082F02LogY
  have hBridge10 : (q11EdgeS003G010082F02LogY ^ 2) = N3.frac (78390053244390917941129) (3682718429453493008476041) := hBridge9.trans hBridge8
  have hInt11 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13562415030636402160680394700055828594269271033681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78390053244390917941129 : Int) * (78390053244390917941129 : Int) * (13562415030636402160680394700055828594269271033681 : Int) = (6145000447658443079974427151781648536309794641 : Int) * 3682718429453493008476041 * 3682718429453493008476041 := rfl
  have hBridge15 : (q11EdgeS003G010082F02LogP1 * (q11EdgeS003G010082F02LogY ^ 2)) = N3.frac (6145000447658443079974427151781648536309794641) (13562415030636402160680394700055828594269271033681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13562415030636402160680394700055828594269271033681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13562415030636402160680394700055828594269271033681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6145000447658443079974427151781648536309794641 : Int) * 13562415030636402160680394700055828594269271033681 = (6145000447658443079974427151781648536309794641 : Int) * 13562415030636402160680394700055828594269271033681 := rfl
  have hBridge19 : (q11EdgeS003G010082F02LogP1 * (q11EdgeS003G010082F02LogY ^ 2)) = q11EdgeS003G010082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F02LogY ^ 2) 1 q11EdgeS003G010082F02LogP1 q11EdgeS003G010082F02LogP2 q11EdgeS003G010082F02LogP1_exact hBridge19
theorem q11EdgeS003G010082F02LogP3_exact : (q11EdgeS003G010082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G010082F02LogP3 := by
  have hBridge1 : q11EdgeS003G010082F02LogP3 = N3.frac (481706912278751379088574116484399938775565146816675586724376517689689) (49946555781221738229837088524633362333108639474689758390024804054592536921) := rfl
  have hBridge2 : q11EdgeS003G010082F02LogP2 = N3.frac (6145000447658443079974427151781648536309794641) (13562415030636402160680394700055828594269271033681) := rfl
  have hBridge3 : q11EdgeS003G010082F02LogY = N3.frac (-279982237373) (1919041018179) := rfl
  have hInt4 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-279982237373 : Int) * (-279982237373 : Int) * (3682718429453493008476041 : Int) = (78390053244390917941129 : Int) * 1919041018179 * 1919041018179 := rfl
  have hBridge8 : (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) = N3.frac (78390053244390917941129) (3682718429453493008476041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F02LogY ^ 2) = (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) := pow_two q11EdgeS003G010082F02LogY
  have hBridge10 : (q11EdgeS003G010082F02LogY ^ 2) = N3.frac (78390053244390917941129) (3682718429453493008476041) := hBridge9.trans hBridge8
  have hInt11 : (13562415030636402160680394700055828594269271033681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49946555781221738229837088524633362333108639474689758390024804054592536921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6145000447658443079974427151781648536309794641 : Int) * (78390053244390917941129 : Int) * (49946555781221738229837088524633362333108639474689758390024804054592536921 : Int) = (481706912278751379088574116484399938775565146816675586724376517689689 : Int) * 13562415030636402160680394700055828594269271033681 * 3682718429453493008476041 := rfl
  have hBridge15 : (q11EdgeS003G010082F02LogP2 * (q11EdgeS003G010082F02LogY ^ 2)) = N3.frac (481706912278751379088574116484399938775565146816675586724376517689689) (49946555781221738229837088524633362333108639474689758390024804054592536921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49946555781221738229837088524633362333108639474689758390024804054592536921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49946555781221738229837088524633362333108639474689758390024804054592536921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (481706912278751379088574116484399938775565146816675586724376517689689 : Int) * 49946555781221738229837088524633362333108639474689758390024804054592536921 = (481706912278751379088574116484399938775565146816675586724376517689689 : Int) * 49946555781221738229837088524633362333108639474689758390024804054592536921 := rfl
  have hBridge19 : (q11EdgeS003G010082F02LogP2 * (q11EdgeS003G010082F02LogY ^ 2)) = q11EdgeS003G010082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F02LogY ^ 2) 2 q11EdgeS003G010082F02LogP2 q11EdgeS003G010082F02LogP3 q11EdgeS003G010082F02LogP2_exact hBridge19
theorem q11EdgeS003G010082F02LogP4_exact : (q11EdgeS003G010082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G010082F02LogP4 := by
  have hBridge1 : q11EdgeS003G010082F02LogP4 = N3.frac (37761030501722465850967370482100544074151293868863033930805800203164639933292563871592318881) (183939101463232201358677527922857698046041766492507177625081683902218230663903180638607634236409761) := rfl
  have hBridge2 : q11EdgeS003G010082F02LogP3 = N3.frac (481706912278751379088574116484399938775565146816675586724376517689689) (49946555781221738229837088524633362333108639474689758390024804054592536921) := rfl
  have hBridge3 : q11EdgeS003G010082F02LogY = N3.frac (-279982237373) (1919041018179) := rfl
  have hInt4 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-279982237373 : Int) * (-279982237373 : Int) * (3682718429453493008476041 : Int) = (78390053244390917941129 : Int) * 1919041018179 * 1919041018179 := rfl
  have hBridge8 : (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) = N3.frac (78390053244390917941129) (3682718429453493008476041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F02LogY ^ 2) = (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) := pow_two q11EdgeS003G010082F02LogY
  have hBridge10 : (q11EdgeS003G010082F02LogY ^ 2) = N3.frac (78390053244390917941129) (3682718429453493008476041) := hBridge9.trans hBridge8
  have hInt11 : (49946555781221738229837088524633362333108639474689758390024804054592536921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183939101463232201358677527922857698046041766492507177625081683902218230663903180638607634236409761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (481706912278751379088574116484399938775565146816675586724376517689689 : Int) * (78390053244390917941129 : Int) * (183939101463232201358677527922857698046041766492507177625081683902218230663903180638607634236409761 : Int) = (37761030501722465850967370482100544074151293868863033930805800203164639933292563871592318881 : Int) * 49946555781221738229837088524633362333108639474689758390024804054592536921 * 3682718429453493008476041 := rfl
  have hBridge15 : (q11EdgeS003G010082F02LogP3 * (q11EdgeS003G010082F02LogY ^ 2)) = N3.frac (37761030501722465850967370482100544074151293868863033930805800203164639933292563871592318881) (183939101463232201358677527922857698046041766492507177625081683902218230663903180638607634236409761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183939101463232201358677527922857698046041766492507177625081683902218230663903180638607634236409761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183939101463232201358677527922857698046041766492507177625081683902218230663903180638607634236409761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37761030501722465850967370482100544074151293868863033930805800203164639933292563871592318881 : Int) * 183939101463232201358677527922857698046041766492507177625081683902218230663903180638607634236409761 = (37761030501722465850967370482100544074151293868863033930805800203164639933292563871592318881 : Int) * 183939101463232201358677527922857698046041766492507177625081683902218230663903180638607634236409761 := rfl
  have hBridge19 : (q11EdgeS003G010082F02LogP3 * (q11EdgeS003G010082F02LogY ^ 2)) = q11EdgeS003G010082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F02LogY ^ 2) 3 q11EdgeS003G010082F02LogP3 q11EdgeS003G010082F02LogP4 q11EdgeS003G010082F02LogP3_exact hBridge19
theorem q11EdgeS003G010082F02LogP5_exact : (q11EdgeS003G010082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G010082F02LogP5 := by
  have hBridge1 : q11EdgeS003G010082F02LogP5 = N3.frac (2960089191593093596066946657237160774355910323328301928886512667894429212932245141076330001113705098391811353156649) (677395918855761190348781497345937014345402242478451178070521227942699910468072781592223482654562240626202131445985827036201) := rfl
  have hBridge2 : q11EdgeS003G010082F02LogP4 = N3.frac (37761030501722465850967370482100544074151293868863033930805800203164639933292563871592318881) (183939101463232201358677527922857698046041766492507177625081683902218230663903180638607634236409761) := rfl
  have hBridge3 : q11EdgeS003G010082F02LogY = N3.frac (-279982237373) (1919041018179) := rfl
  have hInt4 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-279982237373 : Int) * (-279982237373 : Int) * (3682718429453493008476041 : Int) = (78390053244390917941129 : Int) * 1919041018179 * 1919041018179 := rfl
  have hBridge8 : (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) = N3.frac (78390053244390917941129) (3682718429453493008476041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F02LogY ^ 2) = (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) := pow_two q11EdgeS003G010082F02LogY
  have hBridge10 : (q11EdgeS003G010082F02LogY ^ 2) = N3.frac (78390053244390917941129) (3682718429453493008476041) := hBridge9.trans hBridge8
  have hInt11 : (183939101463232201358677527922857698046041766492507177625081683902218230663903180638607634236409761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (677395918855761190348781497345937014345402242478451178070521227942699910468072781592223482654562240626202131445985827036201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37761030501722465850967370482100544074151293868863033930805800203164639933292563871592318881 : Int) * (78390053244390917941129 : Int) * (677395918855761190348781497345937014345402242478451178070521227942699910468072781592223482654562240626202131445985827036201 : Int) = (2960089191593093596066946657237160774355910323328301928886512667894429212932245141076330001113705098391811353156649 : Int) * 183939101463232201358677527922857698046041766492507177625081683902218230663903180638607634236409761 * 3682718429453493008476041 := rfl
  have hBridge15 : (q11EdgeS003G010082F02LogP4 * (q11EdgeS003G010082F02LogY ^ 2)) = N3.frac (2960089191593093596066946657237160774355910323328301928886512667894429212932245141076330001113705098391811353156649) (677395918855761190348781497345937014345402242478451178070521227942699910468072781592223482654562240626202131445985827036201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (677395918855761190348781497345937014345402242478451178070521227942699910468072781592223482654562240626202131445985827036201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (677395918855761190348781497345937014345402242478451178070521227942699910468072781592223482654562240626202131445985827036201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2960089191593093596066946657237160774355910323328301928886512667894429212932245141076330001113705098391811353156649 : Int) * 677395918855761190348781497345937014345402242478451178070521227942699910468072781592223482654562240626202131445985827036201 = (2960089191593093596066946657237160774355910323328301928886512667894429212932245141076330001113705098391811353156649 : Int) * 677395918855761190348781497345937014345402242478451178070521227942699910468072781592223482654562240626202131445985827036201 := rfl
  have hBridge19 : (q11EdgeS003G010082F02LogP4 * (q11EdgeS003G010082F02LogY ^ 2)) = q11EdgeS003G010082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F02LogY ^ 2) 4 q11EdgeS003G010082F02LogP4 q11EdgeS003G010082F02LogP5 q11EdgeS003G010082F02LogP4_exact hBridge19
theorem q11EdgeS003G010082F02LogP6_exact : (q11EdgeS003G010082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G010082F02LogP6 := by
  have hBridge1 : q11EdgeS003G010082F02LogP6 = N3.frac (232041549337128676150699155613439136596444699809175615302189686158500790276377777180881905466942995032119094621641599845748320742096916721) (2494658434406694641691725848919041734184027495785411605014567016616319401344879278793541204424834496060844004086369095094413263931922055470748160241) := rfl
  have hBridge2 : q11EdgeS003G010082F02LogP5 = N3.frac (2960089191593093596066946657237160774355910323328301928886512667894429212932245141076330001113705098391811353156649) (677395918855761190348781497345937014345402242478451178070521227942699910468072781592223482654562240626202131445985827036201) := rfl
  have hBridge3 : q11EdgeS003G010082F02LogY = N3.frac (-279982237373) (1919041018179) := rfl
  have hInt4 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-279982237373 : Int) * (-279982237373 : Int) * (3682718429453493008476041 : Int) = (78390053244390917941129 : Int) * 1919041018179 * 1919041018179 := rfl
  have hBridge8 : (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) = N3.frac (78390053244390917941129) (3682718429453493008476041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F02LogY ^ 2) = (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) := pow_two q11EdgeS003G010082F02LogY
  have hBridge10 : (q11EdgeS003G010082F02LogY ^ 2) = N3.frac (78390053244390917941129) (3682718429453493008476041) := hBridge9.trans hBridge8
  have hInt11 : (677395918855761190348781497345937014345402242478451178070521227942699910468072781592223482654562240626202131445985827036201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2494658434406694641691725848919041734184027495785411605014567016616319401344879278793541204424834496060844004086369095094413263931922055470748160241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2960089191593093596066946657237160774355910323328301928886512667894429212932245141076330001113705098391811353156649 : Int) * (78390053244390917941129 : Int) * (2494658434406694641691725848919041734184027495785411605014567016616319401344879278793541204424834496060844004086369095094413263931922055470748160241 : Int) = (232041549337128676150699155613439136596444699809175615302189686158500790276377777180881905466942995032119094621641599845748320742096916721 : Int) * 677395918855761190348781497345937014345402242478451178070521227942699910468072781592223482654562240626202131445985827036201 * 3682718429453493008476041 := rfl
  have hBridge15 : (q11EdgeS003G010082F02LogP5 * (q11EdgeS003G010082F02LogY ^ 2)) = N3.frac (232041549337128676150699155613439136596444699809175615302189686158500790276377777180881905466942995032119094621641599845748320742096916721) (2494658434406694641691725848919041734184027495785411605014567016616319401344879278793541204424834496060844004086369095094413263931922055470748160241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2494658434406694641691725848919041734184027495785411605014567016616319401344879278793541204424834496060844004086369095094413263931922055470748160241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2494658434406694641691725848919041734184027495785411605014567016616319401344879278793541204424834496060844004086369095094413263931922055470748160241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (232041549337128676150699155613439136596444699809175615302189686158500790276377777180881905466942995032119094621641599845748320742096916721 : Int) * 2494658434406694641691725848919041734184027495785411605014567016616319401344879278793541204424834496060844004086369095094413263931922055470748160241 = (232041549337128676150699155613439136596444699809175615302189686158500790276377777180881905466942995032119094621641599845748320742096916721 : Int) * 2494658434406694641691725848919041734184027495785411605014567016616319401344879278793541204424834496060844004086369095094413263931922055470748160241 := rfl
  have hBridge19 : (q11EdgeS003G010082F02LogP5 * (q11EdgeS003G010082F02LogY ^ 2)) = q11EdgeS003G010082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F02LogY ^ 2) 5 q11EdgeS003G010082F02LogP5 q11EdgeS003G010082F02LogP6 q11EdgeS003G010082F02LogP5_exact hBridge19
def q11EdgeS003G010082F02LogPositive : QI := ⟨((1743740107833 : Rat) / 549755813888), ((3487480215729 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G010082F02LogPositive_exact : logPos q11EdgeS003G010082F02LogArgument q11EdgeS003G010082F02LogK = q11EdgeS003G010082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G010082F02LogArgument q11EdgeS003G010082F02LogK q11EdgeS003G010082F02LogDown q11EdgeS003G010082F02LogUp q11EdgeS003G010082F02LogY q11EdgeS003G010082F02LogH0 q11EdgeS003G010082F02LogP6 q11EdgeS003G010082F02LogPositive
    q11EdgeS003G010082F02LogDown_exact q11EdgeS003G010082F02LogUp_exact q11EdgeS003G010082F02LogY_exact q11EdgeS003G010082F02LogH0_exact q11EdgeS003G010082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F02LogDown = N3.frac (819529390403) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G010082F02LogUp = N3.frac (204882347601) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G010082F02LogY = N3.frac (-279982237373) (1919041018179) := rfl
  have hBridge7 : q11EdgeS003G010082F02LogH0 = N3.frac (87557288303736958839983465381192378732522641144470004940563815853247079291961705614799572767671812974691180649470504167965604) (86932476253156019428093625492728583507659954451401234519050224252646488510069340304335346940668820880362606868901514469645795) := rfl
  have hBridge8 : q11EdgeS003G010082F02LogP6 = N3.frac (232041549337128676150699155613439136596444699809175615302189686158500790276377777180881905466942995032119094621641599845748320742096916721) (2494658434406694641691725848919041734184027495785411605014567016616319401344879278793541204424834496060844004086369095094413263931922055470748160241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819529390403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819529390402 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G010082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1919041018179 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1919041018178 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-279982237373 : Int) * 1 < (0 : Int) * 1919041018179 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279982237372 rfl
  have hBridge16 : q11EdgeS003G010082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G010082F02LogY) = N3.frac (279982237373) (1919041018179) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-279982237373) (1919041018179))
  have hInt18 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (86932476253156019428093625492728583507659954451401234519050224252646488510069340304335346940668820880362606868901514469645795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (166826987741678266485431496342505371455436186236121788464695703721836996645712491511522545920880306725490432232415461499104167626285907305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-279982237373 : Int) * (87557288303736958839983465381192378732522641144470004940563815853247079291961705614799572767671812974691180649470504167965604 : Int) * (166826987741678266485431496342505371455436186236121788464695703721836996645712491511522545920880306725490432232415461499104167626285907305 : Int) = (-24514485477593077732889381327752132512067670988007897309547421046678484287140975032268760884457276120841247381969675004717331601627318292 : Int) * 1919041018179 * 86932476253156019428093625492728583507659954451401234519050224252646488510069340304335346940668820880362606868901514469645795 := rfl
  have hBridge22 : (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogH0) = N3.frac (-24514485477593077732889381327752132512067670988007897309547421046678484287140975032268760884457276120841247381969675004717331601627318292) (166826987741678266485431496342505371455436186236121788464695703721836996645712491511522545920880306725490432232415461499104167626285907305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (166826987741678266485431496342505371455436186236121788464695703721836996645712491511522545920880306725490432232415461499104167626285907305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166826987741678266485431496342505371455436186236121788464695703721836996645712491511522545920880306725490432232415461499104167626285907305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-24514485477593077732889381327752132512067670988007897309547421046678484287140975032268760884457276120841247381969675004717331601627318292 : Int) * (166826987741678266485431496342505371455436186236121788464695703721836996645712491511522545920880306725490432232415461499104167626285907305 : Int) = (-49028970955186155465778762655504265024135341976015794619094842093356968574281950064537521768914552241682494763939350009434663203254636584 : Int) * 1 * 166826987741678266485431496342505371455436186236121788464695703721836996645712491511522545920880306725490432232415461499104167626285907305 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogH0)) = N3.frac (-49028970955186155465778762655504265024135341976015794619094842093356968574281950064537521768914552241682494763939350009434663203254636584) (166826987741678266485431496342505371455436186236121788464695703721836996645712491511522545920880306725490432232415461499104167626285907305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2494658434406694641691725848919041734184027495785411605014567016616319401344879278793541204424834496060844004086369095094413263931922055470748160241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4787351861972653370966033156149330976109509995270967917781757269694211995344348873103796515668424371394164442335992984905181704150518358271051066579779686021139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (279982237373 : Int) * (232041549337128676150699155613439136596444699809175615302189686158500790276377777180881905466942995032119094621641599845748320742096916721 : Int) * (4787351861972653370966033156149330976109509995270967917781757269694211995344348873103796515668424371394164442335992984905181704150518358271051066579779686021139 : Int) = (64967512146906651808270294906872581771433951249840334926981003836701740764968893085279780413926180039742328109562306030943786522829918451150434813933 : Int) * 1919041018179 * 2494658434406694641691725848919041734184027495785411605014567016616319401344879278793541204424834496060844004086369095094413263931922055470748160241 := rfl
  have hBridge32 : ((-q11EdgeS003G010082F02LogY) * q11EdgeS003G010082F02LogP6) = N3.frac (64967512146906651808270294906872581771433951249840334926981003836701740764968893085279780413926180039742328109562306030943786522829918451150434813933) (4787351861972653370966033156149330976109509995270967917781757269694211995344348873103796515668424371394164442335992984905181704150518358271051066579779686021139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1919041018179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-279982237373 : Int) * (-279982237373 : Int) * (3682718429453493008476041 : Int) = (78390053244390917941129 : Int) * 1919041018179 * 1919041018179 := rfl
  have hBridge37 : (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) = N3.frac (78390053244390917941129) (3682718429453493008476041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G010082F02LogY ^ 2) = (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogY) := pow_two q11EdgeS003G010082F02LogY
  have hBridge39 : (q11EdgeS003G010082F02LogY ^ 2) = N3.frac (78390053244390917941129) (3682718429453493008476041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3682718429453493008476041 - (78390053244390917941129 : Int) * 1) * (3682718429453493008476041 : Int) = (3604328376209102090534912 : Int) * 1 * 3682718429453493008476041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G010082F02LogY ^ 2)) = N3.frac (3604328376209102090534912) (3682718429453493008476041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4787351861972653370966033156149330976109509995270967917781757269694211995344348873103796515668424371394164442335992984905181704150518358271051066579779686021139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3682718429453493008476041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4685448668842745498574215035075243718871813717562555948166842440345569133742149777661064308755661746419668069648606030038729559397656309933190005311690504142848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3604328376209102090534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (64967512146906651808270294906872581771433951249840334926981003836701740764968893085279780413926180039742328109562306030943786522829918451150434813933 : Int) * 3682718429453493008476041 * (4685448668842745498574215035075243718871813717562555948166842440345569133742149777661064308755661746419668069648606030038729559397656309933190005311690504142848 : Int) = (64967512146906651808270294906872581771433951249840334926981003836701740764968893085279780413926180039742328109562306030943786522829918451150434813933 : Int) * 4787351861972653370966033156149330976109509995270967917781757269694211995344348873103796515668424371394164442335992984905181704150518358271051066579779686021139 * (3604328376209102090534912 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G010082F02LogY) * q11EdgeS003G010082F02LogP6) / ((1 : Rat) - (q11EdgeS003G010082F02LogY ^ 2))) = N3.frac (64967512146906651808270294906872581771433951249840334926981003836701740764968893085279780413926180039742328109562306030943786522829918451150434813933) (4685448668842745498574215035075243718871813717562555948166842440345569133742149777661064308755661746419668069648606030038729559397656309933190005311690504142848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4685448668842745498574215035075243718871813717562555948166842440345569133742149777661064308755661746419668069648606030038729559397656309933190005311690504142848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2342724334421372749287107517537621859435906858781277974083421220172784566871074888830532154377830873209834034824303015019364779698828154966595002655845252071424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (64967512146906651808270294906872581771433951249840334926981003836701740764968893085279780413926180039742328109562306030943786522829918451150434813933 : Int) * (2342724334421372749287107517537621859435906858781277974083421220172784566871074888830532154377830873209834034824303015019364779698828154966595002655845252071424 : Int) = (64967512146906651808270294906872581771433951249840334926981003836701740764968893085279780413926180039742328109562306030943786522829918451150434813933 : Int) * 1 * 4685448668842745498574215035075243718871813717562555948166842440345569133742149777661064308755661746419668069648606030038729559397656309933190005311690504142848 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G010082F02LogY) * q11EdgeS003G010082F02LogP6) / ((1 : Rat) - (q11EdgeS003G010082F02LogY ^ 2)))) = N3.frac (64967512146906651808270294906872581771433951249840334926981003836701740764968893085279780413926180039742328109562306030943786522829918451150434813933) (2342724334421372749287107517537621859435906858781277974083421220172784566871074888830532154377830873209834034824303015019364779698828154966595002655845252071424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G010082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G010082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G010082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G010082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((204882347601 : Int) * 1099511627776 - (819529390403 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G010082F02LogUp - q11EdgeS003G010082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819529390403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819529390403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819529390403 : Int) = (1 : Int) * 1099511627776 * (819529390403 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G010082F02LogUp - q11EdgeS003G010082F02LogDown) / q11EdgeS003G010082F02LogDown) = N3.frac (1) (819529390403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (166826987741678266485431496342505371455436186236121788464695703721836996645712491511522545920880306725490432232415461499104167626285907305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2342724334421372749287107517537621859435906858781277974083421220172784566871074888830532154377830873209834034824303015019364779698828154966595002655845252071424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (901948868752228508475536394251984415882824140630792020022117169766522058245363832199754879435464886185786103407356660782455440184048839662139076022500422047498240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-49028970955186155465778762655504265024135341976015794619094842093356968574281950064537521768914552241682494763939350009434663203254636584 : Int) * 2342724334421372749287107517537621859435906858781277974083421220172784566871074888830532154377830873209834034824303015019364779698828154966595002655845252071424 - (64967512146906651808270294906872581771433951249840334926981003836701740764968893085279780413926180039742328109562306030943786522829918451150434813933 : Int) * 166826987741678266485431496342505371455436186236121788464695703721836996645712491511522545920880306725490432232415461499104167626285907305) * (901948868752228508475536394251984415882824140630792020022117169766522058245363832199754879435464886185786103407356660782455440184048839662139076022500422047498240 : Int) = (-265074766930176509423297257250098465374504762869991077979835879997783400053412480986037113553122474242741155229913251105568286313227921180947910792619224489995117 : Int) * 166826987741678266485431496342505371455436186236121788464695703721836996645712491511522545920880306725490432232415461499104167626285907305 * 2342724334421372749287107517537621859435906858781277974083421220172784566871074888830532154377830873209834034824303015019364779698828154966595002655845252071424 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082F02LogY) * q11EdgeS003G010082F02LogP6) / ((1 : Rat) - (q11EdgeS003G010082F02LogY ^ 2))))) = N3.frac (-265074766930176509423297257250098465374504762869991077979835879997783400053412480986037113553122474242741155229913251105568286313227921180947910792619224489995117) (901948868752228508475536394251984415882824140630792020022117169766522058245363832199754879435464886185786103407356660782455440184048839662139076022500422047498240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G010082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (901948868752228508475536394251984415882824140630792020022117169766522058245363832199754879435464886185786103407356660782455440184048839662139076022500422047498240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17203309416813440484534004101791084592491610348335113907282203097658578076274181980128381336888597224918100422045834746979817203217484277003079910707481804800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-265074766930176509423297257250098465374504762869991077979835879997783400053412480986037113553122474242741155229913251105568286313227921180947910792619224489995117 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 901948868752228508475536394251984415882824140630792020022117169766522058245363832199754879435464886185786103407356660782455440184048839662139076022500422047498240) * (17203309416813440484534004101791084592491610348335113907282203097658578076274181980128381336888597224918100422045834746979817203217484277003079910707481804800000000000000000000 : Int) = (54566227149849323832754556093190588708181164260666720093743594843172855460951872226543599680723247215003707751517648608615208434342810701061862383531019769338578432880658213383 : Int) * 901948868752228508475536394251984415882824140630792020022117169766522058245363832199754879435464886185786103407356660782455440184048839662139076022500422047498240 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082F02LogY) * q11EdgeS003G010082F02LogP6) / ((1 : Rat) - (q11EdgeS003G010082F02LogY ^ 2))))) + ((q11EdgeS003G010082F02LogK : Rat) * L2.lo)) = N3.frac (54566227149849323832754556093190588708181164260666720093743594843172855460951872226543599680723247215003707751517648608615208434342810701061862383531019769338578432880658213383) (17203309416813440484534004101791084592491610348335113907282203097658578076274181980128381336888597224918100422045834746979817203217484277003079910707481804800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (166826987741678266485431496342505371455436186236121788464695703721836996645712491511522545920880306725490432232415461499104167626285907305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2342724334421372749287107517537621859435906858781277974083421220172784566871074888830532154377830873209834034824303015019364779698828154966595002655845252071424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (901948868752228508475536394251984415882824140630792020022117169766522058245363832199754879435464886185786103407356660782455440184048839662139076022500422047498240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-49028970955186155465778762655504265024135341976015794619094842093356968574281950064537521768914552241682494763939350009434663203254636584 : Int) * 2342724334421372749287107517537621859435906858781277974083421220172784566871074888830532154377830873209834034824303015019364779698828154966595002655845252071424 + (64967512146906651808270294906872581771433951249840334926981003836701740764968893085279780413926180039742328109562306030943786522829918451150434813933 : Int) * 166826987741678266485431496342505371455436186236121788464695703721836996645712491511522545920880306725490432232415461499104167626285907305) * (901948868752228508475536394251984415882824140630792020022117169766522058245363832199754879435464886185786103407356660782455440184048839662139076022500422047498240 : Int) = (-265074766880151525070179135357730338296212874905986935517458822104008027099152140597011065877457043324017996599311658461205310669401205558368873585233389683266707 : Int) * 166826987741678266485431496342505371455436186236121788464695703721836996645712491511522545920880306725490432232415461499104167626285907305 * 2342724334421372749287107517537621859435906858781277974083421220172784566871074888830532154377830873209834034824303015019364779698828154966595002655845252071424 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082F02LogY) * q11EdgeS003G010082F02LogP6) / ((1 : Rat) - (q11EdgeS003G010082F02LogY ^ 2))))) = N3.frac (-265074766880151525070179135357730338296212874905986935517458822104008027099152140597011065877457043324017996599311658461205310669401205558368873585233389683266707) (901948868752228508475536394251984415882824140630792020022117169766522058245363832199754879435464886185786103407356660782455440184048839662139076022500422047498240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (901948868752228508475536394251984415882824140630792020022117169766522058245363832199754879435464886185786103407356660782455440184048839662139076022500422047498240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819529390403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (901948868752228508475536394251984415882824140630792020022117169766522058245363832199754879435464886185786103407356660782455440184048839662139076022500422047498240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-265074766880151525070179135357730338296212874905986935517458822104008027099152140597011065877457043324017996599311658461205310669401205558368873585233389683266707 : Int) * 819529390403 + (1 : Int) * 901948868752228508475536394251984415882824140630792020022117169766522058245363832199754879435464886185786103407356660782455440184048839662139076022500422047498240) * (901948868752228508475536394251984415882824140630792020022117169766522058245363832199754879435464886185786103407356660782455440184048839662139076022500422047498240 : Int) = (-265074766879050955793086218543841466149413150077664994513223391578062839620505875690817867516378258901264451709584021587990649019650063875293494505316852087444627 : Int) * 901948868752228508475536394251984415882824140630792020022117169766522058245363832199754879435464886185786103407356660782455440184048839662139076022500422047498240 * 819529390403 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082F02LogY) * q11EdgeS003G010082F02LogP6) / ((1 : Rat) - (q11EdgeS003G010082F02LogY ^ 2))))) + ((q11EdgeS003G010082F02LogUp - q11EdgeS003G010082F02LogDown) / q11EdgeS003G010082F02LogDown)) = N3.frac (-265074766879050955793086218543841466149413150077664994513223391578062839620505875690817867516378258901264451709584021587990649019650063875293494505316852087444627) (901948868752228508475536394251984415882824140630792020022117169766522058245363832199754879435464886185786103407356660782455440184048839662139076022500422047498240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G010082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (901948868752228508475536394251984415882824140630792020022117169766522058245363832199754879435464886185786103407356660782455440184048839662139076022500422047498240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17203309416813440484534004101791084592491610348335113907282203097658578076274181980128381336888597224918100422045834746979817203217484277003079910707481804800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-265074766879050955793086218543841466149413150077664994513223391578062839620505875690817867516378258901264451709584021587990649019650063875293494505316852087444627 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 901948868752228508475536394251984415882824140630792020022117169766522058245363832199754879435464886185786103407356660782455440184048839662139076022500422047498240) * (17203309416813440484534004101791084592491610348335113907282203097658578076274181980128381336888597224918100422045834746979817203217484277003079910707481804800000000000000000000 : Int) = (54566227150824466381024224348996903973216207877220713424623313797695456026538290209485262589810829507607686441045285211942131190740337262981393127858996312781517912329215153657 : Int) * 901948868752228508475536394251984415882824140630792020022117169766522058245363832199754879435464886185786103407356660782455440184048839662139076022500422047498240 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082F02LogY) * q11EdgeS003G010082F02LogP6) / ((1 : Rat) - (q11EdgeS003G010082F02LogY ^ 2))))) + ((q11EdgeS003G010082F02LogUp - q11EdgeS003G010082F02LogDown) / q11EdgeS003G010082F02LogDown)) + ((q11EdgeS003G010082F02LogK : Rat) * L2.hi)) = N3.frac (54566227150824466381024224348996903973216207877220713424623313797695456026538290209485262589810829507607686441045285211942131190740337262981393127858996312781517912329215153657) (17203309416813440484534004101791084592491610348335113907282203097658578076274181980128381336888597224918100422045834746979817203217484277003079910707481804800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17203309416813440484534004101791084592491610348335113907282203097658578076274181980128381336888597224918100422045834746979817203217484277003079910707481804800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3487480215666 : Int) * 17203309416813440484534004101791084592491610348335113907282203097658578076274181980128381336888597224918100422045834746979817203217484277003079910707481804800000000000000000000 ≤ (54566227149849323832754556093190588708181164260666720093743594843172855460951872226543599680723247215003707751517648608615208434342810701061862383531019769338578432880658213383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8329012994808993479383028437305982641120547893773692644874619329580268395860448046796982959599390683105371716319920847619199262894829849934093931021513613659672943046277726208 rfl
  have hInt115 : (54566227149849323832754556093190588708181164260666720093743594843172855460951872226543599680723247215003707751517648608615208434342810701061862383531019769338578432880658213383 : Int) * 1099511627776 < ((3487480215666 : Int)+1) * 17203309416813440484534004101791084592491610348335113907282203097658578076274181980128381336888597224918100422045834746979817203217484277003079910707481804800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8874296422004447005150975664485101951371062454561421262407583768078309680413733933331398377289206541812728705725913899360617940322654427068985979685968191140327056953722273791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082F02LogY) * q11EdgeS003G010082F02LogP6) / ((1 : Rat) - (q11EdgeS003G010082F02LogY ^ 2))))) + ((q11EdgeS003G010082F02LogK : Rat) * L2.lo))) = N3.frac (3487480215666) 1099511627776 := root129_rdn_cert (3487480215666 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17203309416813440484534004101791084592491610348335113907282203097658578076274181980128381336888597224918100422045834746979817203217484277003079910707481804800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3487480215729 : Int)-1) * 17203309416813440484534004101791084592491610348335113907282203097658578076274181980128381336888597224918100422045834746979817203217484277003079910707481804800000000000000000000 < (54566227150824466381024224348996903973216207877220713424623313797695456026538290209485262589810829507607686441045285211942131190740337262981393127858996312781517912329215153657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13904399713995279587391234565576402427079893325604584145923492123329112088167551298008449561860897394730191811662623506531680499750908497873507964450008138796613197934029176831 rfl
  have hInt119 : (54566227150824466381024224348996903973216207877220713424623313797695456026538290209485262589810829507607686441045285211942131190740337262981393127858996312781517912329215153657 : Int) * 1099511627776 ≤ (3487480215729 : Int) * 17203309416813440484534004101791084592491610348335113907282203097658578076274181980128381336888597224918100422045834746979817203217484277003079910707481804800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3298909702818160897142769536214682165411717022730529761358710974329465988106630682119931775027699830187908610383211240448136703466575779129571946257473666003386802065970823168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082F02LogY) * q11EdgeS003G010082F02LogP6) / ((1 : Rat) - (q11EdgeS003G010082F02LogY ^ 2))))) + ((q11EdgeS003G010082F02LogUp - q11EdgeS003G010082F02LogDown) / q11EdgeS003G010082F02LogDown)) + ((q11EdgeS003G010082F02LogK : Rat) * L2.hi))) = N3.frac (3487480215729) 1099511627776 := root129_rup_cert (3487480215729 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G010082F02LogPositive.lo = N3.frac (1743740107833) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G010082F02LogPositive.hi = N3.frac (3487480215729) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3487480215666 : Int) * 549755813888 = (1743740107833 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082F02LogY) * q11EdgeS003G010082F02LogP6) / ((1 : Rat) - (q11EdgeS003G010082F02LogY ^ 2))))) + ((q11EdgeS003G010082F02LogK : Rat) * L2.lo))) = q11EdgeS003G010082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3487480215729 : Int) * 1099511627776 = (3487480215729 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G010082F02LogY * q11EdgeS003G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082F02LogY) * q11EdgeS003G010082F02LogP6) / ((1 : Rat) - (q11EdgeS003G010082F02LogY ^ 2))))) + ((q11EdgeS003G010082F02LogUp - q11EdgeS003G010082F02LogDown) / q11EdgeS003G010082F02LogDown)) + ((q11EdgeS003G010082F02LogK : Rat) * L2.hi))) = q11EdgeS003G010082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G010082F02LogValue : QI := ⟨((1743740107833 : Rat) / 549755813888), ((3487480215729 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G010082F02LogValue_exact : logI q11EdgeS003G010082F02LogArgument = q11EdgeS003G010082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G010082F02LogArgument q11EdgeS003G010082F02LogK q11EdgeS003G010082F02LogPositive q11EdgeS003G010082F02LogValue q11EdgeS003G010082F02LogK_exact q11EdgeS003G010082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F02LogArgument = N3.frac (2382121104108688645036187960267076282008681) (99873242932482800886878219161242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99873242932482800886878219161242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99873242932482800886878219161242024999999 rfl
  have hInt7 : (0 : Int) * 99873242932482800886878219161242025000000 < (2382121104108688645036187960267076282008681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2382121104108688645036187960267076282008680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G010082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082F02LogPositive.lo = N3.frac (1743740107833) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G010082F02LogPositive.hi = N3.frac (3487480215729) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G010082F02LogValue.lo = N3.frac (1743740107833) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G010082F02LogValue.hi = N3.frac (3487480215729) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1743740107833 : Int) * 549755813888 = (1743740107833 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G010082F02LogPositive.lo = q11EdgeS003G010082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3487480215729 : Int) * 1099511627776 = (3487480215729 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G010082F02LogPositive.hi = q11EdgeS003G010082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G010082F02AtanMagnitude : Rat := ((1541538407110413817709 : Rat) / 76029228012500000000)
def q11EdgeS003G010082F02AtanReduced : Rat := ((76029228012500000000 : Rat) / 1541538407110413817709)
def q11EdgeS003G010082F02AtanRatio : Rat := ((76029228012500000000 : Rat) / 1541538407110413817709)
def q11EdgeS003G010082F02AtanDown : Rat := ((3389269279 : Rat) / 68719476736)
def q11EdgeS003G010082F02AtanUp : Rat := ((54228308465 : Rat) / 1099511627776)
def q11EdgeS003G010082F02AtanIndex : Nat := 0
theorem q11EdgeS003G010082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G010082F02AtanArgument = q11EdgeS003G010082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G010082F02AtanArgument = N3.frac (1541538407110413817709) (76029228012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt5 : (0 : Int) * 76029228012500000000 ≤ (1541538407110413817709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1541538407110413817709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G010082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G010082F02AtanMagnitude = N3.frac (1541538407110413817709) (76029228012500000000) := rfl
  have hInt8 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1541538407110413817709 : Int) * 76029228012500000000 = (1541538407110413817709 : Int) * 76029228012500000000 := rfl
  have hBridge11 : q11EdgeS003G010082F02AtanArgument = q11EdgeS003G010082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G010082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G010082F02AtanMagnitude = q11EdgeS003G010082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G010082F02AtanMagnitude = N3.frac (1541538407110413817709) (76029228012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt5 : (1 : Int) * 76029228012500000000 < (1541538407110413817709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465509179097913817708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G010082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1541538407110413817709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1541538407110413817709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 76029228012500000000 * (1541538407110413817709 : Int) = (76029228012500000000 : Int) * 1 * (1541538407110413817709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G010082F02AtanMagnitude) = N3.frac (76029228012500000000) (1541538407110413817709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G010082F02AtanReduced = N3.frac (76029228012500000000) (1541538407110413817709) := rfl
  have hInt14 : (1541538407110413817709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1541538407110413817709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (76029228012500000000 : Int) * 1541538407110413817709 = (76029228012500000000 : Int) * 1541538407110413817709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G010082F02AtanMagnitude) = q11EdgeS003G010082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G010082F02AtanIndex_exact : atIdx q11EdgeS003G010082F02AtanReduced = q11EdgeS003G010082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G010082F02AtanReduced = N3.frac (76029228012500000000) (1541538407110413817709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1541538407110413817709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1541538407110413817708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (76029228012500000000 : Int) * 8 < (1 : Int) * 1541538407110413817709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 933304583010413817708 rfl
  have hBridge13 : q11EdgeS003G010082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G010082F02AtanIndex]
theorem q11EdgeS003G010082F02AtanRatio_exact : (q11EdgeS003G010082F02AtanReduced - (q11EdgeS003G010082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G010082F02AtanReduced * ((q11EdgeS003G010082F02AtanIndex : Rat) / 4)) = q11EdgeS003G010082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G010082F02AtanReduced = N3.frac (76029228012500000000) (1541538407110413817709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G010082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G010082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G010082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G010082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1541538407110413817709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1541538407110413817709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((76029228012500000000 : Int) * 1 - (0 : Int) * 1541538407110413817709) * (1541538407110413817709 : Int) = (76029228012500000000 : Int) * 1541538407110413817709 * 1 := rfl
  have hBridge16 : (q11EdgeS003G010082F02AtanReduced - ((q11EdgeS003G010082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (76029228012500000000) (1541538407110413817709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1541538407110413817709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76029228012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1541538407110413817709 * 1 := rfl
  have hBridge22 : (q11EdgeS003G010082F02AtanReduced * ((q11EdgeS003G010082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G010082F02AtanReduced * ((q11EdgeS003G010082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1541538407110413817709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1541538407110413817709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (76029228012500000000 : Int) * 1 * (1541538407110413817709 : Int) = (76029228012500000000 : Int) * 1541538407110413817709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082F02AtanReduced - ((q11EdgeS003G010082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082F02AtanReduced * ((q11EdgeS003G010082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (76029228012500000000) (1541538407110413817709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G010082F02AtanRatio = N3.frac (76029228012500000000) (1541538407110413817709) := rfl
  have hInt35 : (1541538407110413817709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1541538407110413817709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (76029228012500000000 : Int) * 1541538407110413817709 = (76029228012500000000 : Int) * 1541538407110413817709 := rfl
  have hBridge38 : ((q11EdgeS003G010082F02AtanReduced - ((q11EdgeS003G010082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082F02AtanReduced * ((q11EdgeS003G010082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G010082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G010082F02AtanDown_exact : rdn q11EdgeS003G010082F02AtanRatio = q11EdgeS003G010082F02AtanDown := by
  have hBridge1 : q11EdgeS003G010082F02AtanRatio = N3.frac (76029228012500000000) (1541538407110413817709) := rfl
  have hInt2 : 0 < (1541538407110413817709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54228308464 : Int) * 1541538407110413817709 ≤ (76029228012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 689800861788482211024 rfl
  have hInt4 : (76029228012500000000 : Int) * 1099511627776 < ((54228308464 : Int)+1) * 1541538407110413817709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 851737545321931606684 rfl
  have hBridge5 : (rdn q11EdgeS003G010082F02AtanRatio) = N3.frac (54228308464) 1099511627776 := root129_rdn_cert (54228308464 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082F02AtanDown = N3.frac (3389269279) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54228308464 : Int) * 68719476736 = (3389269279 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G010082F02AtanRatio) = q11EdgeS003G010082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G010082F02AtanUp_exact : rup q11EdgeS003G010082F02AtanRatio = q11EdgeS003G010082F02AtanUp := by
  have hBridge1 : q11EdgeS003G010082F02AtanRatio = N3.frac (76029228012500000000) (1541538407110413817709) := rfl
  have hInt2 : 0 < (1541538407110413817709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54228308465 : Int)-1) * 1541538407110413817709 < (76029228012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 689800861788482211023 rfl
  have hInt4 : (76029228012500000000 : Int) * 1099511627776 ≤ (54228308465 : Int) * 1541538407110413817709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 851737545321931606685 rfl
  have hBridge5 : (rup q11EdgeS003G010082F02AtanRatio) = N3.frac (54228308465) 1099511627776 := root129_rup_cert (54228308465 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082F02AtanUp = N3.frac (54228308465) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54228308465 : Int) * 1099511627776 = (54228308465 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G010082F02AtanRatio) = q11EdgeS003G010082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G010082F02AtanH0 : Rat := ((739191940932288061705820017242166453722982081681129370095063046262012440026444925196623697374100684173869351343 : Rat) / (315 * 2 ^ 360))
def q11EdgeS003G010082F02AtanH1 : Rat := ((52142858518949572580391026002478077822712874736190057620674736735764758320251714637596817 : Rat) / (315 * 2 ^ 288))
def q11EdgeS003G010082F02AtanH2 : Rat := ((6623168405063565838738870750380092358421844528704976256362704624943 : Rat) / (315 * 2 ^ 216))
def q11EdgeS003G010082F02AtanH3 : Rat := ((200327736925452612760235471416167140046750365 : Rat) / (63 * 2 ^ 144))
def q11EdgeS003G010082F02AtanH4 : Rat := ((4712967908668721702917 : Rat) / (9 * 2 ^ 72))
def q11EdgeS003G010082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082F02AtanP1 : Rat := ((11487146245573179841 : Rat) / (1 * 2 ^ 72))
def q11EdgeS003G010082F02AtanP2 : Rat := ((131954528867186001341834229220128785281 : Rat) / (1 * 2 ^ 144))
def q11EdgeS003G010082F02AtanP3 : Rat := ((1515780970863073454905739609965009984409801390991886720321 : Rat) / (1 * 2 ^ 216))
def q11EdgeS003G010082F02AtanP4 : Rat := ((17411997688561023742549765665211521523427705028155650804931048807288602248961 : Rat) / (1 * 2 ^ 288))
def q11EdgeS003G010082F02AtanP5 : Rat := ((200014163876082649404208162494316356217152440481312173162428081242178896526775826979616708395201 : Rat) / (1 * 2 ^ 360))
def q11EdgeS003G010082F02AtanP6 : Rat := ((2297591951630601538061442277683298744471339473727737919923415983408255241636123665250446584132013358329149674343041 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS003G010082F02AtanH6_exact : hsum (-q11EdgeS003G010082F02AtanDown ^ 2) 6 0 = q11EdgeS003G010082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G010082F02AtanDown = N3.frac (3389269279) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3389269279 : Int) * (3389269279 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11487146245573179841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F02AtanDown ^ 2) = (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) := pow_two q11EdgeS003G010082F02AtanDown
  have hBridge8 : (q11EdgeS003G010082F02AtanDown ^ 2) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F02AtanDown ^ 2)) = N3.frac (-11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G010082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G010082F02AtanH5_exact : hsum (-q11EdgeS003G010082F02AtanDown ^ 2) 5 1 = q11EdgeS003G010082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G010082F02AtanDown = N3.frac (3389269279) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3389269279 : Int) * (3389269279 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11487146245573179841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F02AtanDown ^ 2) = (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) := pow_two q11EdgeS003G010082F02AtanDown
  have hBridge8 : (q11EdgeS003G010082F02AtanDown ^ 2) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F02AtanDown ^ 2)) = N3.frac (-11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11487146245573179841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F02AtanDown ^ 2)) * q11EdgeS003G010082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082F02AtanDown ^ 2)) * q11EdgeS003G010082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082F02AtanDown ^ 2)) * q11EdgeS003G010082F02AtanH6)) = q11EdgeS003G010082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F02AtanDown ^ 2) 5 0 q11EdgeS003G010082F02AtanH6 q11EdgeS003G010082F02AtanH5 q11EdgeS003G010082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_95bc98bb8f9d56a0 : q11EdgeS003G010082F02AtanH4 = N3.frac (4712967908668721702917) (((9 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G010082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F02AtanH4_exact : hsum (-q11EdgeS003G010082F02AtanDown ^ 2) 4 2 = q11EdgeS003G010082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G010082F02AtanDown = N3.frac (3389269279) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3389269279 : Int) * (3389269279 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11487146245573179841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F02AtanDown ^ 2) = (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) := pow_two q11EdgeS003G010082F02AtanDown
  have hBridge8 : (q11EdgeS003G010082F02AtanDown ^ 2) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F02AtanDown ^ 2)) = N3.frac (-11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F02AtanH4 = N3.frac (4712967908668721702917) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_95bc98bb8f9d56a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-11487146245573179841 : Int) * (1 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (-1044286022324834531 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F02AtanDown ^ 2)) * q11EdgeS003G010082F02AtanH5) = N3.frac (-1044286022324834531) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 72 : Nat) : Int) + (-1044286022324834531 : Int) * 9) * (((9 * 2 ^ 72 : Nat) : Int) : Int) = (4712967908668721702917 : Int) * 9 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082F02AtanDown ^ 2)) * q11EdgeS003G010082F02AtanH5)) = N3.frac (4712967908668721702917) (((9 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (4712967908668721702917 : Int) * ((9 * 2 ^ 72 : Nat) : Int) = (4712967908668721702917 : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082F02AtanDown ^ 2)) * q11EdgeS003G010082F02AtanH5)) = q11EdgeS003G010082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F02AtanDown ^ 2) 4 1 q11EdgeS003G010082F02AtanH5 q11EdgeS003G010082F02AtanH4 q11EdgeS003G010082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ac63f254f8205960 : q11EdgeS003G010082F02AtanH3 = N3.frac (200327736925452612760235471416167140046750365) (((63 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G010082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F02AtanH3_exact : hsum (-q11EdgeS003G010082F02AtanDown ^ 2) 3 3 = q11EdgeS003G010082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G010082F02AtanDown = N3.frac (3389269279) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3389269279 : Int) * (3389269279 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11487146245573179841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F02AtanDown ^ 2) = (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) := pow_two q11EdgeS003G010082F02AtanDown
  have hBridge8 : (q11EdgeS003G010082F02AtanDown ^ 2) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F02AtanDown ^ 2)) = N3.frac (-11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F02AtanH3 = N3.frac (200327736925452612760235471416167140046750365) (((63 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_ac63f254f8205960
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F02AtanH4 = N3.frac (4712967908668721702917) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_95bc98bb8f9d56a0
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-11487146245573179841 : Int) * (4712967908668721702917 : Int) * (((9 * 2 ^ 144 : Nat) : Int) : Int) = (-54138551617570787655141862524016215296197 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F02AtanDown ^ 2)) * q11EdgeS003G010082F02AtanH4) = N3.frac (-54138551617570787655141862524016215296197) (((9 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 144 : Nat) : Int) + (-54138551617570787655141862524016215296197 : Int) * 7) * (((63 * 2 ^ 144 : Nat) : Int) : Int) = (200327736925452612760235471416167140046750365 : Int) * 7 * ((9 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082F02AtanDown ^ 2)) * q11EdgeS003G010082F02AtanH4)) = N3.frac (200327736925452612760235471416167140046750365) (((63 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (200327736925452612760235471416167140046750365 : Int) * ((63 * 2 ^ 144 : Nat) : Int) = (200327736925452612760235471416167140046750365 : Int) * ((63 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082F02AtanDown ^ 2)) * q11EdgeS003G010082F02AtanH4)) = q11EdgeS003G010082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F02AtanDown ^ 2) 3 2 q11EdgeS003G010082F02AtanH4 q11EdgeS003G010082F02AtanH3 q11EdgeS003G010082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0ae21d934a6ca6cc : q11EdgeS003G010082F02AtanH2 = N3.frac (6623168405063565838738870750380092358421844528704976256362704624943) (((315 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G010082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F02AtanH2_exact : hsum (-q11EdgeS003G010082F02AtanDown ^ 2) 2 4 = q11EdgeS003G010082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G010082F02AtanDown = N3.frac (3389269279) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3389269279 : Int) * (3389269279 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11487146245573179841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F02AtanDown ^ 2) = (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) := pow_two q11EdgeS003G010082F02AtanDown
  have hBridge8 : (q11EdgeS003G010082F02AtanDown ^ 2) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F02AtanDown ^ 2)) = N3.frac (-11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F02AtanH2 = N3.frac (6623168405063565838738870750380092358421844528704976256362704624943) (((315 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0ae21d934a6ca6cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F02AtanH3 = N3.frac (200327736925452612760235471416167140046750365) (((63 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_ac63f254f8205960
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-11487146245573179841 : Int) * (200327736925452612760235471416167140046750365 : Int) * (((63 * 2 ^ 216 : Nat) : Int) : Int) = (-2301194011107384645992998738228975533709296305923550531777391965 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((63 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F02AtanDown ^ 2)) * q11EdgeS003G010082F02AtanH3) = N3.frac (-2301194011107384645992998738228975533709296305923550531777391965) (((63 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 216 : Nat) : Int) + (-2301194011107384645992998738228975533709296305923550531777391965 : Int) * 5) * (((315 * 2 ^ 216 : Nat) : Int) : Int) = (6623168405063565838738870750380092358421844528704976256362704624943 : Int) * 5 * ((63 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082F02AtanDown ^ 2)) * q11EdgeS003G010082F02AtanH3)) = N3.frac (6623168405063565838738870750380092358421844528704976256362704624943) (((315 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (6623168405063565838738870750380092358421844528704976256362704624943 : Int) * ((315 * 2 ^ 216 : Nat) : Int) = (6623168405063565838738870750380092358421844528704976256362704624943 : Int) * ((315 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082F02AtanDown ^ 2)) * q11EdgeS003G010082F02AtanH3)) = q11EdgeS003G010082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F02AtanDown ^ 2) 2 3 q11EdgeS003G010082F02AtanH3 q11EdgeS003G010082F02AtanH2 q11EdgeS003G010082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1a2827922c2ba8ab : q11EdgeS003G010082F02AtanH1 = N3.frac (52142858518949572580391026002478077822712874736190057620674736735764758320251714637596817) (((315 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G010082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F02AtanH1_exact : hsum (-q11EdgeS003G010082F02AtanDown ^ 2) 1 5 = q11EdgeS003G010082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G010082F02AtanDown = N3.frac (3389269279) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3389269279 : Int) * (3389269279 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11487146245573179841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F02AtanDown ^ 2) = (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) := pow_two q11EdgeS003G010082F02AtanDown
  have hBridge8 : (q11EdgeS003G010082F02AtanDown ^ 2) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F02AtanDown ^ 2)) = N3.frac (-11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F02AtanH1 = N3.frac (52142858518949572580391026002478077822712874736190057620674736735764758320251714637596817) (((315 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_1a2827922c2ba8ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F02AtanH2 = N3.frac (6623168405063565838738870750380092358421844528704976256362704624943) (((315 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0ae21d934a6ca6cc
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-11487146245573179841 : Int) * (6623168405063565838738870750380092358421844528704976256362704624943 : Int) * (((315 * 2 ^ 288 : Nat) : Int) : Int) = (-76081304078024845924110052938110387835021097531452710573980838016988866064289793374063 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((315 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F02AtanDown ^ 2)) * q11EdgeS003G010082F02AtanH2) = N3.frac (-76081304078024845924110052938110387835021097531452710573980838016988866064289793374063) (((315 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 288 : Nat) : Int) + (-76081304078024845924110052938110387835021097531452710573980838016988866064289793374063 : Int) * 3) * (((315 * 2 ^ 288 : Nat) : Int) : Int) = (52142858518949572580391026002478077822712874736190057620674736735764758320251714637596817 : Int) * 3 * ((315 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082F02AtanDown ^ 2)) * q11EdgeS003G010082F02AtanH2)) = N3.frac (52142858518949572580391026002478077822712874736190057620674736735764758320251714637596817) (((315 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (52142858518949572580391026002478077822712874736190057620674736735764758320251714637596817 : Int) * ((315 * 2 ^ 288 : Nat) : Int) = (52142858518949572580391026002478077822712874736190057620674736735764758320251714637596817 : Int) * ((315 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082F02AtanDown ^ 2)) * q11EdgeS003G010082F02AtanH2)) = q11EdgeS003G010082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F02AtanDown ^ 2) 1 4 q11EdgeS003G010082F02AtanH2 q11EdgeS003G010082F02AtanH1 q11EdgeS003G010082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_52fe0b7f28f9551d : q11EdgeS003G010082F02AtanH0 = N3.frac (739191940932288061705820017242166453722982081681129370095063046262012440026444925196623697374100684173869351343) (((315 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G010082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F02AtanH0_exact : hsum (-q11EdgeS003G010082F02AtanDown ^ 2) 0 6 = q11EdgeS003G010082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G010082F02AtanDown = N3.frac (3389269279) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3389269279 : Int) * (3389269279 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11487146245573179841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F02AtanDown ^ 2) = (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) := pow_two q11EdgeS003G010082F02AtanDown
  have hBridge8 : (q11EdgeS003G010082F02AtanDown ^ 2) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F02AtanDown ^ 2)) = N3.frac (-11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F02AtanH0 = N3.frac (739191940932288061705820017242166453722982081681129370095063046262012440026444925196623697374100684173869351343) (((315 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_52fe0b7f28f9551d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F02AtanH1 = N3.frac (52142858518949572580391026002478077822712874736190057620674736735764758320251714637596817) (((315 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_1a2827922c2ba8ab
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-11487146245573179841 : Int) * (52142858518949572580391026002478077822712874736190057620674736735764758320251714637596817 : Int) * (((315 * 2 ^ 360 : Nat) : Int) : Int) = (-598972641469405079366370746474709900357921224991389177733609770633402884656734494441487117101457281190166097 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((315 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F02AtanDown ^ 2)) * q11EdgeS003G010082F02AtanH1) = N3.frac (-598972641469405079366370746474709900357921224991389177733609770633402884656734494441487117101457281190166097) (((315 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 360 : Nat) : Int) + (-598972641469405079366370746474709900357921224991389177733609770633402884656734494441487117101457281190166097 : Int) * 1) * (((315 * 2 ^ 360 : Nat) : Int) : Int) = (739191940932288061705820017242166453722982081681129370095063046262012440026444925196623697374100684173869351343 : Int) * 1 * ((315 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082F02AtanDown ^ 2)) * q11EdgeS003G010082F02AtanH1)) = N3.frac (739191940932288061705820017242166453722982081681129370095063046262012440026444925196623697374100684173869351343) (((315 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (739191940932288061705820017242166453722982081681129370095063046262012440026444925196623697374100684173869351343 : Int) * ((315 * 2 ^ 360 : Nat) : Int) = (739191940932288061705820017242166453722982081681129370095063046262012440026444925196623697374100684173869351343 : Int) * ((315 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082F02AtanDown ^ 2)) * q11EdgeS003G010082F02AtanH1)) = q11EdgeS003G010082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F02AtanDown ^ 2) 0 5 q11EdgeS003G010082F02AtanH1 q11EdgeS003G010082F02AtanH0 q11EdgeS003G010082F02AtanH1_exact hBridge33
theorem q11EdgeS003G010082F02AtanP0_exact : (q11EdgeS003G010082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G010082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G010082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4beef94aa44c5d4d : q11EdgeS003G010082F02AtanP1 = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G010082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F02AtanP1_exact : (q11EdgeS003G010082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G010082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G010082F02AtanP1 = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_4beef94aa44c5d4d
  have hBridge2 : q11EdgeS003G010082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082F02AtanDown = N3.frac (3389269279) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3389269279 : Int) * (3389269279 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11487146245573179841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F02AtanDown ^ 2) = (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) := pow_two q11EdgeS003G010082F02AtanDown
  have hBridge10 : (q11EdgeS003G010082F02AtanDown ^ 2) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11487146245573179841 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11487146245573179841 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F02AtanP0 * (q11EdgeS003G010082F02AtanDown ^ 2)) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11487146245573179841 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (11487146245573179841 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F02AtanP0 * (q11EdgeS003G010082F02AtanDown ^ 2)) = q11EdgeS003G010082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F02AtanDown ^ 2) 0 q11EdgeS003G010082F02AtanP0 q11EdgeS003G010082F02AtanP1 q11EdgeS003G010082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d6b4590ca2ed338a : q11EdgeS003G010082F02AtanP2 = N3.frac (131954528867186001341834229220128785281) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G010082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F02AtanP2_exact : (q11EdgeS003G010082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G010082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G010082F02AtanP2 = N3.frac (131954528867186001341834229220128785281) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_d6b4590ca2ed338a
  have hBridge2 : q11EdgeS003G010082F02AtanP1 = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_4beef94aa44c5d4d
  have hBridge3 : q11EdgeS003G010082F02AtanDown = N3.frac (3389269279) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3389269279 : Int) * (3389269279 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11487146245573179841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F02AtanDown ^ 2) = (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) := pow_two q11EdgeS003G010082F02AtanDown
  have hBridge10 : (q11EdgeS003G010082F02AtanDown ^ 2) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11487146245573179841 : Int) * (11487146245573179841 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (131954528867186001341834229220128785281 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F02AtanP1 * (q11EdgeS003G010082F02AtanDown ^ 2)) = N3.frac (131954528867186001341834229220128785281) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131954528867186001341834229220128785281 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (131954528867186001341834229220128785281 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F02AtanP1 * (q11EdgeS003G010082F02AtanDown ^ 2)) = q11EdgeS003G010082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F02AtanDown ^ 2) 1 q11EdgeS003G010082F02AtanP1 q11EdgeS003G010082F02AtanP2 q11EdgeS003G010082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9c606b4eb0fd8809 : q11EdgeS003G010082F02AtanP3 = N3.frac (1515780970863073454905739609965009984409801390991886720321) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G010082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F02AtanP3_exact : (q11EdgeS003G010082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G010082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G010082F02AtanP3 = N3.frac (1515780970863073454905739609965009984409801390991886720321) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_9c606b4eb0fd8809
  have hBridge2 : q11EdgeS003G010082F02AtanP2 = N3.frac (131954528867186001341834229220128785281) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_d6b4590ca2ed338a
  have hBridge3 : q11EdgeS003G010082F02AtanDown = N3.frac (3389269279) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3389269279 : Int) * (3389269279 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11487146245573179841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F02AtanDown ^ 2) = (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) := pow_two q11EdgeS003G010082F02AtanDown
  have hBridge10 : (q11EdgeS003G010082F02AtanDown ^ 2) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131954528867186001341834229220128785281 : Int) * (11487146245573179841 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (1515780970863073454905739609965009984409801390991886720321 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F02AtanP2 * (q11EdgeS003G010082F02AtanDown ^ 2)) = N3.frac (1515780970863073454905739609965009984409801390991886720321) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1515780970863073454905739609965009984409801390991886720321 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (1515780970863073454905739609965009984409801390991886720321 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F02AtanP2 * (q11EdgeS003G010082F02AtanDown ^ 2)) = q11EdgeS003G010082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F02AtanDown ^ 2) 2 q11EdgeS003G010082F02AtanP2 q11EdgeS003G010082F02AtanP3 q11EdgeS003G010082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dda4f59c368bfd16 : q11EdgeS003G010082F02AtanP4 = N3.frac (17411997688561023742549765665211521523427705028155650804931048807288602248961) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G010082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F02AtanP4_exact : (q11EdgeS003G010082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G010082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G010082F02AtanP4 = N3.frac (17411997688561023742549765665211521523427705028155650804931048807288602248961) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_dda4f59c368bfd16
  have hBridge2 : q11EdgeS003G010082F02AtanP3 = N3.frac (1515780970863073454905739609965009984409801390991886720321) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_9c606b4eb0fd8809
  have hBridge3 : q11EdgeS003G010082F02AtanDown = N3.frac (3389269279) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3389269279 : Int) * (3389269279 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11487146245573179841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F02AtanDown ^ 2) = (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) := pow_two q11EdgeS003G010082F02AtanDown
  have hBridge10 : (q11EdgeS003G010082F02AtanDown ^ 2) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1515780970863073454905739609965009984409801390991886720321 : Int) * (11487146245573179841 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (17411997688561023742549765665211521523427705028155650804931048807288602248961 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F02AtanP3 * (q11EdgeS003G010082F02AtanDown ^ 2)) = N3.frac (17411997688561023742549765665211521523427705028155650804931048807288602248961) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17411997688561023742549765665211521523427705028155650804931048807288602248961 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (17411997688561023742549765665211521523427705028155650804931048807288602248961 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F02AtanP3 * (q11EdgeS003G010082F02AtanDown ^ 2)) = q11EdgeS003G010082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F02AtanDown ^ 2) 3 q11EdgeS003G010082F02AtanP3 q11EdgeS003G010082F02AtanP4 q11EdgeS003G010082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f04b8c7b60349fc7 : q11EdgeS003G010082F02AtanP5 = N3.frac (200014163876082649404208162494316356217152440481312173162428081242178896526775826979616708395201) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G010082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F02AtanP5_exact : (q11EdgeS003G010082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G010082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G010082F02AtanP5 = N3.frac (200014163876082649404208162494316356217152440481312173162428081242178896526775826979616708395201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_f04b8c7b60349fc7
  have hBridge2 : q11EdgeS003G010082F02AtanP4 = N3.frac (17411997688561023742549765665211521523427705028155650804931048807288602248961) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_dda4f59c368bfd16
  have hBridge3 : q11EdgeS003G010082F02AtanDown = N3.frac (3389269279) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3389269279 : Int) * (3389269279 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11487146245573179841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F02AtanDown ^ 2) = (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) := pow_two q11EdgeS003G010082F02AtanDown
  have hBridge10 : (q11EdgeS003G010082F02AtanDown ^ 2) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17411997688561023742549765665211521523427705028155650804931048807288602248961 : Int) * (11487146245573179841 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (200014163876082649404208162494316356217152440481312173162428081242178896526775826979616708395201 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F02AtanP4 * (q11EdgeS003G010082F02AtanDown ^ 2)) = N3.frac (200014163876082649404208162494316356217152440481312173162428081242178896526775826979616708395201) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200014163876082649404208162494316356217152440481312173162428081242178896526775826979616708395201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (200014163876082649404208162494316356217152440481312173162428081242178896526775826979616708395201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F02AtanP4 * (q11EdgeS003G010082F02AtanDown ^ 2)) = q11EdgeS003G010082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F02AtanDown ^ 2) 4 q11EdgeS003G010082F02AtanP4 q11EdgeS003G010082F02AtanP5 q11EdgeS003G010082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_671f0ff1d4d77706 : q11EdgeS003G010082F02AtanP6 = N3.frac (2297591951630601538061442277683298744471339473727737919923415983408255241636123665250446584132013358329149674343041) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS003G010082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F02AtanP6_exact : (q11EdgeS003G010082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G010082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G010082F02AtanP6 = N3.frac (2297591951630601538061442277683298744471339473727737919923415983408255241636123665250446584132013358329149674343041) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_671f0ff1d4d77706
  have hBridge2 : q11EdgeS003G010082F02AtanP5 = N3.frac (200014163876082649404208162494316356217152440481312173162428081242178896526775826979616708395201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_f04b8c7b60349fc7
  have hBridge3 : q11EdgeS003G010082F02AtanDown = N3.frac (3389269279) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3389269279 : Int) * (3389269279 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11487146245573179841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F02AtanDown ^ 2) = (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanDown) := pow_two q11EdgeS003G010082F02AtanDown
  have hBridge10 : (q11EdgeS003G010082F02AtanDown ^ 2) = N3.frac (11487146245573179841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (200014163876082649404208162494316356217152440481312173162428081242178896526775826979616708395201 : Int) * (11487146245573179841 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (2297591951630601538061442277683298744471339473727737919923415983408255241636123665250446584132013358329149674343041 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F02AtanP5 * (q11EdgeS003G010082F02AtanDown ^ 2)) = N3.frac (2297591951630601538061442277683298744471339473727737919923415983408255241636123665250446584132013358329149674343041) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2297591951630601538061442277683298744471339473727737919923415983408255241636123665250446584132013358329149674343041 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (2297591951630601538061442277683298744471339473727737919923415983408255241636123665250446584132013358329149674343041 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F02AtanP5 * (q11EdgeS003G010082F02AtanDown ^ 2)) = q11EdgeS003G010082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F02AtanDown ^ 2) 5 q11EdgeS003G010082F02AtanP5 q11EdgeS003G010082F02AtanP6 q11EdgeS003G010082F02AtanP5_exact hBridge19
def q11EdgeS003G010082F02AtanSeries : QI := ⟨((153803542506793900830654807146802847497547190452541834741436212319949319171500325354399329565395611716793041231282275804681565036151914916974171 : Rat) / (4095 * 2 ^ 468)), ((153803542509632426335920416283024851040894853889723674587420848338613435202825913859264458241845235740319776760706186212544931652357549515633061 : Rat) / (4095 * 2 ^ 468))⟩
def q11EdgeS003G010082F02AtanShifted : QI := ⟨((153803542506793900830654807146802847497547190452541834741436212319949319171500325354399329565395611716793041231282275804681565036151914916974171 : Rat) / (4095 * 2 ^ 468)), ((153803542509632426335920416283024851040894853889723674587420848338613435202825913859264458241845235740319776760706186212544931652357549515633061 : Rat) / (4095 * 2 ^ 468))⟩
def q11EdgeS003G010082F02AtanPositive : QI := ⟨((90572937735153637551755579209064024033617967267844692309025620046892337149719708377405725911445958519979306223696344257935814500227867182485997488045986576047 : Rat) / (78105926513671875 * 2 ^ 468)), ((90572937735207778129469937370219555530596752331537581932925357494874588344855005860538212391785725750059415202429510076854803568472865897930889717288392558929 : Rat) / (78105926513671875 * 2 ^ 468))⟩
def q11EdgeS003G010082F02AtanValue : QI := ⟨((1672924423731 : Rat) / 1099511627776), ((1672924423733 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cc6d9e0886852609 : q11EdgeS003G010082F02AtanSeries.lo = N3.frac (153803542506793900830654807146802847497547190452541834741436212319949319171500325354399329565395611716793041231282275804681565036151914916974171) (((4095 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G010082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4d998c272fc633c : q11EdgeS003G010082F02AtanSeries.hi = N3.frac (153803542509632426335920416283024851040894853889723674587420848338613435202825913859264458241845235740319776760706186212544931652357549515633061) (((4095 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G010082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F02AtanSeries_exact : atser q11EdgeS003G010082F02AtanRatio = q11EdgeS003G010082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G010082F02AtanRatio q11EdgeS003G010082F02AtanDown q11EdgeS003G010082F02AtanUp q11EdgeS003G010082F02AtanH0 q11EdgeS003G010082F02AtanP6 q11EdgeS003G010082F02AtanSeries
    q11EdgeS003G010082F02AtanDown_exact q11EdgeS003G010082F02AtanUp_exact q11EdgeS003G010082F02AtanH0_exact q11EdgeS003G010082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F02AtanDown = N3.frac (3389269279) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G010082F02AtanUp = N3.frac (54228308465) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G010082F02AtanH0 = N3.frac (739191940932288061705820017242166453722982081681129370095063046262012440026444925196623697374100684173869351343) (((315 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_52fe0b7f28f9551d
  have hBridge7 : q11EdgeS003G010082F02AtanP6 = N3.frac (2297591951630601538061442277683298744471339473727737919923415983408255241636123665250446584132013358329149674343041) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_671f0ff1d4d77706
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (3389269279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3389269279 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G010082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (3389269279 : Int) * (739191940932288061705820017242166453722982081681129370095063046262012440026444925196623697374100684173869351343 : Int) * (((315 * 2 ^ 396 : Nat) : Int) : Int) = (2505320536686186546717992119942125065007678345709320448087818492263994547697459732554369732033432419123376887066487291697 : Int) * 68719476736 * ((315 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanH0) = N3.frac (2505320536686186546717992119942125065007678345709320448087818492263994547697459732554369732033432419123376887066487291697) (((315 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3389269279 : Int) * (2297591951630601538061442277683298744471339473727737919923415983408255241636123665250446584132013358329149674343041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7787157817339251749241795526183791726015981974285449742159795825303173205468035635278218448629121755802605761443723368737439 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanP6) = N3.frac (7787157817339251749241795526183791726015981974285449742159795825303173205468035635278218448629121755802605761443723368737439) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7787157817339251749241795526183791726015981974285449742159795825303173205468035635278218448629121755802605761443723368737439 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (7787157817339251749241795526183791726015981974285449742159795825303173205468035635278218448629121755802605761443723368737439 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanP6) / (13 : Rat)) = N3.frac (7787157817339251749241795526183791726015981974285449742159795825303173205468035635278218448629121755802605761443723368737439) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((2505320536686186546717992119942125065007678345709320448087818492263994547697459732554369732033432419123376887066487291697 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (7787157817339251749241795526183791726015981974285449742159795825303173205468035635278218448629121755802605761443723368737439 : Int) * ((315 * 2 ^ 396 : Nat) : Int)) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (153803542506793900830654807146802847497547190452541834741436212319949319171500325354399329565395611716793041231282275804681565036151914916974171 : Int) * ((315 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanH0) - ((q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanP6) / (13 : Rat))) = N3.frac (153803542506793900830654807146802847497547190452541834741436212319949319171500325354399329565395611716793041231282275804681565036151914916974171) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((2505320536686186546717992119942125065007678345709320448087818492263994547697459732554369732033432419123376887066487291697 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (7787157817339251749241795526183791726015981974285449742159795825303173205468035635278218448629121755802605761443723368737439 : Int) * ((315 * 2 ^ 396 : Nat) : Int)) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (153803542506793905736564232070531449519878371948330622131504856119782656732171695295398449010258061942070663867628981960323194745697637221560741 : Int) * ((315 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanH0) + ((q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanP6) / (13 : Rat))) = N3.frac (153803542506793905736564232070531449519878371948330622131504856119782656732171695295398449010258061942070663867628981960323194745697637221560741) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54228308465 : Int) * 68719476736 - (3389269279 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS003G010082F02AtanUp - q11EdgeS003G010082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((153803542506793905736564232070531449519878371948330622131504856119782656732171695295398449010258061942070663867628981960323194745697637221560741 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 468 : Nat) : Int)) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (153803542509632426335920416283024851040894853889723674587420848338613435202825913859264458241845235740319776760706186212544931652357549515633061 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanH0) + ((q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G010082F02AtanUp - q11EdgeS003G010082F02AtanDown)) = N3.frac (153803542509632426335920416283024851040894853889723674587420848338613435202825913859264458241845235740319776760706186212544931652357549515633061) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G010082F02AtanSeries.lo = N3.frac (153803542506793900830654807146802847497547190452541834741436212319949319171500325354399329565395611716793041231282275804681565036151914916974171) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cc6d9e0886852609
  have hBridge52 : q11EdgeS003G010082F02AtanSeries.hi = N3.frac (153803542509632426335920416283024851040894853889723674587420848338613435202825913859264458241845235740319776760706186212544931652357549515633061) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e4d998c272fc633c
  have hInt53 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (153803542506793900830654807146802847497547190452541834741436212319949319171500325354399329565395611716793041231282275804681565036151914916974171 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) = (153803542506793900830654807146802847497547190452541834741436212319949319171500325354399329565395611716793041231282275804681565036151914916974171 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanH0) - ((q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanP6) / (13 : Rat))) = q11EdgeS003G010082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (153803542509632426335920416283024851040894853889723674587420848338613435202825913859264458241845235740319776760706186212544931652357549515633061 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) = (153803542509632426335920416283024851040894853889723674587420848338613435202825913859264458241845235740319776760706186212544931652357549515633061 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanH0) + ((q11EdgeS003G010082F02AtanDown * q11EdgeS003G010082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G010082F02AtanUp - q11EdgeS003G010082F02AtanDown)) = q11EdgeS003G010082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5b7f92e13614bf73 : q11EdgeS003G010082F02AtanShifted.lo = N3.frac (153803542506793900830654807146802847497547190452541834741436212319949319171500325354399329565395611716793041231282275804681565036151914916974171) (((4095 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G010082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05789682b5dabbbf : q11EdgeS003G010082F02AtanShifted.hi = N3.frac (153803542509632426335920416283024851040894853889723674587420848338613435202825913859264458241845235740319776760706186212544931652357549515633061) (((4095 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G010082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F02AtanShifted_exact : atanS q11EdgeS003G010082F02AtanReduced = q11EdgeS003G010082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G010082F02AtanReduced q11EdgeS003G010082F02AtanRatio q11EdgeS003G010082F02AtanIndex q11EdgeS003G010082F02AtanSeries q11EdgeS003G010082F02AtanShifted
    q11EdgeS003G010082F02AtanIndex_exact q11EdgeS003G010082F02AtanRatio_exact q11EdgeS003G010082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F02AtanSeries.lo = N3.frac (153803542506793900830654807146802847497547190452541834741436212319949319171500325354399329565395611716793041231282275804681565036151914916974171) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cc6d9e0886852609
  have hBridge5 : q11EdgeS003G010082F02AtanSeries.hi = N3.frac (153803542509632426335920416283024851040894853889723674587420848338613435202825913859264458241845235740319776760706186212544931652357549515633061) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e4d998c272fc633c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) + (153803542506793900830654807146802847497547190452541834741436212319949319171500325354399329565395611716793041231282275804681565036151914916974171 : Int) * 1) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (153803542506793900830654807146802847497547190452541834741436212319949319171500325354399329565395611716793041231282275804681565036151914916974171 : Int) * 1 * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G010082F02AtanSeries.lo) = N3.frac (153803542506793900830654807146802847497547190452541834741436212319949319171500325354399329565395611716793041231282275804681565036151914916974171) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) + (153803542509632426335920416283024851040894853889723674587420848338613435202825913859264458241845235740319776760706186212544931652357549515633061 : Int) * 1) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (153803542509632426335920416283024851040894853889723674587420848338613435202825913859264458241845235740319776760706186212544931652357549515633061 : Int) * 1 * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G010082F02AtanSeries.hi) = N3.frac (153803542509632426335920416283024851040894853889723674587420848338613435202825913859264458241845235740319776760706186212544931652357549515633061) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G010082F02AtanShifted.lo = N3.frac (153803542506793900830654807146802847497547190452541834741436212319949319171500325354399329565395611716793041231282275804681565036151914916974171) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5b7f92e13614bf73
  have hBridge17 : q11EdgeS003G010082F02AtanShifted.hi = N3.frac (153803542509632426335920416283024851040894853889723674587420848338613435202825913859264458241845235740319776760706186212544931652357549515633061) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_05789682b5dabbbf
  have hInt18 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (153803542506793900830654807146802847497547190452541834741436212319949319171500325354399329565395611716793041231282275804681565036151914916974171 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) = (153803542506793900830654807146802847497547190452541834741436212319949319171500325354399329565395611716793041231282275804681565036151914916974171 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G010082F02AtanSeries.lo) = q11EdgeS003G010082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (153803542509632426335920416283024851040894853889723674587420848338613435202825913859264458241845235740319776760706186212544931652357549515633061 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) = (153803542509632426335920416283024851040894853889723674587420848338613435202825913859264458241845235740319776760706186212544931652357549515633061 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G010082F02AtanSeries.hi) = q11EdgeS003G010082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G010082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_394feb6a1859cc8b : q11EdgeS003G010082F02AtanPositive.lo = N3.frac (90572937735153637551755579209064024033617967267844692309025620046892337149719708377405725911445958519979306223696344257935814500227867182485997488045986576047) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G010082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b5d40f5bcaee12f : q11EdgeS003G010082F02AtanPositive.hi = N3.frac (90572937735207778129469937370219555530596752331537581932925357494874588344855005860538212391785725750059415202429510076854803568472865897930889717288392558929) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G010082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F02AtanPositive_exact : atanP q11EdgeS003G010082F02AtanMagnitude = q11EdgeS003G010082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G010082F02AtanMagnitude q11EdgeS003G010082F02AtanReduced q11EdgeS003G010082F02AtanShifted q11EdgeS003G010082F02AtanPositive
    q11EdgeS003G010082F02AtanReduced_exact q11EdgeS003G010082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F02AtanMagnitude = N3.frac (1541538407110413817709) (76029228012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt7 : (1 : Int) * 76029228012500000000 < (1541538407110413817709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465509179097913817708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G010082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G010082F02AtanShifted.lo = N3.frac (153803542506793900830654807146802847497547190452541834741436212319949319171500325354399329565395611716793041231282275804681565036151914916974171) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5b7f92e13614bf73
  have hBridge24 : q11EdgeS003G010082F02AtanShifted.hi = N3.frac (153803542509632426335920416283024851040894853889723674587420848338613435202825913859264458241845235740319776760706186212544931652357549515633061) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_05789682b5dabbbf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) - (153803542509632426335920416283024851040894853889723674587420848338613435202825913859264458241845235740319776760706186212544931652357549515633061 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) = (90572937735153637551755579209064024033617967267844692309025620046892337149719708377405725911445958519979306223696344257935814500227867182485997488045986576047 : Int) * 100000000000000000000 * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082F02AtanShifted.hi) = N3.frac (90572937735153637551755579209064024033617967267844692309025620046892337149719708377405725911445958519979306223696344257935814500227867182485997488045986576047) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) - (153803542506793900830654807146802847497547190452541834741436212319949319171500325354399329565395611716793041231282275804681565036151914916974171 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) = (90572937735207778129469937370219555530596752331537581932925357494874588344855005860538212391785725750059415202429510076854803568472865897930889717288392558929 : Int) * 200000000000000000000 * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082F02AtanShifted.lo) = N3.frac (90572937735207778129469937370219555530596752331537581932925357494874588344855005860538212391785725750059415202429510076854803568472865897930889717288392558929) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G010082F02AtanPositive.lo = N3.frac (90572937735153637551755579209064024033617967267844692309025620046892337149719708377405725911445958519979306223696344257935814500227867182485997488045986576047) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_394feb6a1859cc8b
  have hBridge46 : q11EdgeS003G010082F02AtanPositive.hi = N3.frac (90572937735207778129469937370219555530596752331537581932925357494874588344855005860538212391785725750059415202429510076854803568472865897930889717288392558929) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5b5d40f5bcaee12f
  have hInt47 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (90572937735153637551755579209064024033617967267844692309025620046892337149719708377405725911445958519979306223696344257935814500227867182485997488045986576047 : Int) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) = (90572937735153637551755579209064024033617967267844692309025620046892337149719708377405725911445958519979306223696344257935814500227867182485997488045986576047 : Int) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082F02AtanShifted.hi) = q11EdgeS003G010082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (90572937735207778129469937370219555530596752331537581932925357494874588344855005860538212391785725750059415202429510076854803568472865897930889717288392558929 : Int) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) = (90572937735207778129469937370219555530596752331537581932925357494874588344855005860538212391785725750059415202429510076854803568472865897930889717288392558929 : Int) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082F02AtanShifted.lo) = q11EdgeS003G010082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G010082F02AtanValue_exact : atanI q11EdgeS003G010082F02AtanArgument = q11EdgeS003G010082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G010082F02AtanArgument q11EdgeS003G010082F02AtanMagnitude q11EdgeS003G010082F02AtanPositive q11EdgeS003G010082F02AtanValue
    q11EdgeS003G010082F02AtanMagnitude_exact q11EdgeS003G010082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F02AtanArgument = N3.frac (1541538407110413817709) (76029228012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt7 : (0 : Int) * 76029228012500000000 ≤ (1541538407110413817709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1541538407110413817709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G010082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082F02AtanPositive.lo = N3.frac (90572937735153637551755579209064024033617967267844692309025620046892337149719708377405725911445958519979306223696344257935814500227867182485997488045986576047) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_394feb6a1859cc8b
  have hBridge10 : q11EdgeS003G010082F02AtanPositive.hi = N3.frac (90572937735207778129469937370219555530596752331537581932925357494874588344855005860538212391785725750059415202429510076854803568472865897930889717288392558929) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5b5d40f5bcaee12f
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1672924423731 : Int) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) ≤ (90572937735153637551755579209064024033617967267844692309025620046892337149719708377405725911445958519979306223696344257935814500227867182485997488045986576047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 48356742699504024675763431057586380856313558007961274321288674631928687113125992630650963107971747289212446562832523399972199048590290610089801773281781481472 rfl
  have hInt13 : (90572937735153637551755579209064024033617967267844692309025620046892337149719708377405725911445958519979306223696344257935814500227867182485997488045986576047 : Int) * 1099511627776 < ((1672924423731 : Int)+1) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11171348820306179660226188808441190507249669432330074815765372680965670583361297289764083945485488730214003956720676572784284824793249716310198226718218518527 rfl
  have hBridge14 : (rdn q11EdgeS003G010082F02AtanPositive.lo) = N3.frac (1672924423731) 1099511627776 := root129_rdn_cert (1672924423731 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1672924423733 : Int)-1) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) < (90572937735207778129469937370219555530596752331537581932925357494874588344855005860538212391785725750059415202429510076854803568472865897930889717288392558929 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 48356845911140791678962380541140801012555238698770679634223765639166677649634816174926404744837845356162111960621050529623804365049237282900951298510793211903 rfl
  have hInt17 : (90572937735207778129469937370219555530596752331537581932925357494874588344855005860538212391785725750059415202429510076854803568472865897930889717288392558929 : Int) * 1099511627776 ≤ (1672924423733 : Int) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11171245608669412657027239324886770351007988741520669502830281673727680046852473745488642308619390663264338558932149443132679508334303043499048701489206788096 rfl
  have hBridge18 : (rup q11EdgeS003G010082F02AtanPositive.hi) = N3.frac (1672924423733) 1099511627776 := root129_rup_cert (1672924423733 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G010082F02AtanValue.lo = N3.frac (1672924423731) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G010082F02AtanValue.hi = N3.frac (1672924423733) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672924423731 : Int) * 1099511627776 = (1672924423731 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G010082F02AtanPositive.lo) = q11EdgeS003G010082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672924423733 : Int) * 1099511627776 = (1672924423733 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G010082F02AtanPositive.hi) = q11EdgeS003G010082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G010082F02 : EV := ⟨⟨((886232108295 : Rat) / 274877906944), ((443116054167 : Rat) / 137438953472)⟩, ⟨((1743740107833 : Rat) / 1099511627776), ((3487480215729 : Rat) / 2199023255552)⟩, ⟨((1672924423731 : Rat) / 1099511627776), ((1672924423733 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G010082F02AtU_exact : edge q11EdgeS003G010082F02U q11EdgeS003G010082Y = q11EdgeS003G010082F02 := by
  refine q11Edge082_exact q11EdgeS003G010082F02U q11EdgeS003G010082Y q11EdgeS003G010082F02LogArgument q11EdgeS003G010082F02AtanArgument q11EdgeS003G010082F02LogValue q11EdgeS003G010082F02AtanValue q11EdgeS003G010082F02
    q11EdgeS003G010082F02LogArgument_exact q11EdgeS003G010082F02AtanArgument_exact q11EdgeS003G010082F02LogValue_exact q11EdgeS003G010082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F02U = N3.frac (1541538407110413817709) (316027281943320205000) := rfl
  have hBridge5 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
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
  have hInt17 : 0 < (316027281943320205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316027281943320204999 rfl
  have hInt18 : (0 : Int) * 316027281943320205000 ≤ (1541538407110413817709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1541538407110413817709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G010082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63205456388664041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63205456388664040 rfl
  have hInt22 : (0 : Int) * 63205456388664041 ≤ (15205845602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15205845602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G010082F02LogValue.lo = N3.frac (1743740107833) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G010082F02LogValue.hi = N3.frac (3487480215729) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1743740107833 : Int) * (1099511627776 : Int) = (1743740107833 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F02LogValue.lo) = N3.frac (1743740107833) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3487480215729 : Int) * (2199023255552 : Int) = (3487480215729 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F02LogValue.hi) = N3.frac (3487480215729) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G010082F02AtanValue.lo = N3.frac (1672924423731) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G010082F02AtanValue.hi = N3.frac (1672924423733) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1743740107833 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (644228480057 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F02LogValue.lo) - (1 : Rat)) = N3.frac (644228480057) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (347475671191124891169540014080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1541538407110413817709 : Int) * (644228480057 : Int) * (347475671191124891169540014080000 : Int) = (993102944962230775158959739929413 : Int) * 316027281943320205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F02LogValue.lo) - (1 : Rat))) = N3.frac (993102944962230775158959739929413) (347475671191124891169540014080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15205845602500000 : Int) * (1672924423731 : Int) * (2171722944944530569809625088 : Int) = (794944702872027281028984375 : Int) * 63205456388664041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G010082Y * q11EdgeS003G010082F02AtanValue.lo) = N3.frac (794944702872027281028984375) (2171722944944530569809625088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (347475671191124891169540014080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (347475671191124891169540014080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((993102944962230775158959739929413 : Int) * 2171722944944530569809625088 + (794944702872027281028984375 : Int) * 347475671191124891169540014080000) * (347475671191124891169540014080000 : Int) = (1120294097421755140123597239929413 : Int) * 347475671191124891169540014080000 * 2171722944944530569809625088 := rfl
  have hBridge57 : ((q11EdgeS003G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F02AtanValue.lo)) = N3.frac (1120294097421755140123597239929413) (347475671191124891169540014080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3487480215729 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1288456960177 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F02LogValue.hi) - (1 : Rat)) = N3.frac (1288456960177) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1541538407110413817709 : Int) * (1288456960177 : Int) * (694951342382249782339080028160000 : Int) = (1986205890021578469965875550374493 : Int) * 316027281943320205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F02LogValue.hi) - (1 : Rat))) = N3.frac (1986205890021578469965875550374493) (694951342382249782339080028160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15205845602500000 : Int) * (1672924423733 : Int) * (2171722944944530569809625088 : Int) = (794944702872977646379140625 : Int) * 63205456388664041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G010082Y * q11EdgeS003G010082F02AtanValue.hi) = N3.frac (794944702872977646379140625) (2171722944944530569809625088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1986205890021578469965875550374493 : Int) * 2171722944944530569809625088 + (794944702872977646379140625 : Int) * 694951342382249782339080028160000) * (694951342382249782339080028160000 : Int) = (2240588194940931316807200550374493 : Int) * 694951342382249782339080028160000 * 2171722944944530569809625088 := rfl
  have hBridge77 : ((q11EdgeS003G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F02AtanValue.hi)) = N3.frac (2240588194940931316807200550374493) (694951342382249782339080028160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (347475671191124891169540014080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3544928433180 : Int) * 347475671191124891169540014080000 ≤ (1120294097421755140123597239929413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315494136855871249480171795775488 rfl
  have hInt80 : (1120294097421755140123597239929413 : Int) * 1099511627776 < ((3544928433180 : Int)+1) * 347475671191124891169540014080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31981534335253641689368218304511 rfl
  have hBridge81 : (rdn ((q11EdgeS003G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F02AtanValue.lo))) = N3.frac (3544928433180) 1099511627776 := root129_rdn_cert (3544928433180 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (694951342382249782339080028160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3544928433336 : Int)-1) * 694951342382249782339080028160000 < (2240588194940931316807200550374493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29092692180508329525402107117567 rfl
  have hInt84 : (2240588194940931316807200550374493 : Int) * 1099511627776 ≤ (3544928433336 : Int) * 694951342382249782339080028160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 665858650201741452813677921042432 rfl
  have hBridge85 : (rup ((q11EdgeS003G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F02AtanValue.hi))) = N3.frac (3544928433336) 1099511627776 := root129_rup_cert (3544928433336 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G010082F02.g.lo = N3.frac (886232108295) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3544928433180 : Int) * 274877906944 = (886232108295 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F02AtanValue.lo))) = q11EdgeS003G010082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G010082F02.g.hi = N3.frac (443116054167) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3544928433336 : Int) * 137438953472 = (443116054167 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F02AtanValue.hi))) = q11EdgeS003G010082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G010082F02.l.lo = N3.frac (1743740107833) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1743740107833 : Int) * 1099511627776 = (1743740107833 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F02LogValue.lo) = q11EdgeS003G010082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G010082F02.l.hi = N3.frac (3487480215729) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3487480215729 : Int) * 2199023255552 = (3487480215729 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F02LogValue.hi) = q11EdgeS003G010082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G010082F02.a.lo = N3.frac (1672924423731) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1672924423731 : Int) * 1099511627776 = (1672924423731 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G010082F02AtanValue.lo = q11EdgeS003G010082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G010082F02.a.hi = N3.frac (1672924423733) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1672924423733 : Int) * 1099511627776 = (1672924423733 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G010082F02AtanValue.hi = q11EdgeS003G010082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G010082F02_exact : edge (q11EdgeS003G010082X + frequencyEdge 2) q11EdgeS003G010082Y = q11EdgeS003G010082F02 := by
  rw [q11EdgeS003G010082F02U_exact]
  exact q11EdgeS003G010082F02AtU_exact

end Li2Lean.P0.Q11Data
end
