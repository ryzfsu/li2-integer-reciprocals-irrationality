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
def q11EdgeS003G010082F01U : Rat := ((1225511125167093612709 : Rat) / 316027281943320205000)
def q11EdgeS003G010082F01LogArgument : Rat := ((1507657961420492502310718300658145286318681 : Rat) / 99873242932482800886878219161242025000000)
def q11EdgeS003G010082F01AtanArgument : Rat := ((1225511125167093612709 : Rat) / 76029228012500000000)
theorem q11EdgeS003G010082F01U_exact : q11EdgeS003G010082X + frequencyEdge 1 = q11EdgeS003G010082F01U := by
  have hBridge1 : q11EdgeS003G010082X = N3.frac (751470202252113305209) (316027281943320205000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751470202252113305209 : Int) * 2 + (3 : Int) * 316027281943320205000) * (316027281943320205000 : Int) = (1225511125167093612709 : Int) * 316027281943320205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G010082X + frequencyEdge 1) = N3.frac (1225511125167093612709) (316027281943320205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G010082F01U = N3.frac (1225511125167093612709) (316027281943320205000) := rfl
  have hInt9 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1225511125167093612709 : Int) * 316027281943320205000 = (1225511125167093612709 : Int) * 316027281943320205000 := rfl
  have hBridge12 : (q11EdgeS003G010082X + frequencyEdge 1) = q11EdgeS003G010082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G010082F01LogArgument_exact : q11EdgeS003G010082F01U ^ 2 + q11EdgeS003G010082Y ^ 2 = q11EdgeS003G010082F01LogArgument := by
  have hBridge1 : q11EdgeS003G010082F01U = N3.frac (1225511125167093612709) (316027281943320205000) := rfl
  have hInt2 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1225511125167093612709 : Int) * (1225511125167093612709 : Int) * (99873242932482800886878219161242025000000 : Int) = (1501877517908315787610562050658145286318681 : Int) * 316027281943320205000 * 316027281943320205000 := rfl
  have hBridge6 : (q11EdgeS003G010082F01U * q11EdgeS003G010082F01U) = N3.frac (1501877517908315787610562050658145286318681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F01U ^ 2) = (q11EdgeS003G010082F01U * q11EdgeS003G010082F01U) := pow_two q11EdgeS003G010082F01U
  have hBridge8 : (q11EdgeS003G010082F01U ^ 2) = N3.frac (1501877517908315787610562050658145286318681) (99873242932482800886878219161242025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1501877517908315787610562050658145286318681 : Int) * 3994929717299312035475128766449681 + (231217740487068588006250000000000 : Int) * 99873242932482800886878219161242025000000) * (99873242932482800886878219161242025000000 : Int) = (1507657961420492502310718300658145286318681 : Int) * 99873242932482800886878219161242025000000 * 3994929717299312035475128766449681 := rfl
  have hBridge21 : ((q11EdgeS003G010082F01U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = N3.frac (1507657961420492502310718300658145286318681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G010082F01LogArgument = N3.frac (1507657961420492502310718300658145286318681) (99873242932482800886878219161242025000000) := rfl
  have hInt23 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1507657961420492502310718300658145286318681 : Int) * 99873242932482800886878219161242025000000 = (1507657961420492502310718300658145286318681 : Int) * 99873242932482800886878219161242025000000 := rfl
  have hBridge26 : ((q11EdgeS003G010082F01U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = q11EdgeS003G010082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G010082F01AtanArgument_exact : q11EdgeS003G010082F01U / q11EdgeS003G010082Y = q11EdgeS003G010082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G010082F01U = N3.frac (1225511125167093612709) (316027281943320205000) := rfl
  have hBridge2 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15205845602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1225511125167093612709 : Int) * 63205456388664041 * (76029228012500000000 : Int) = (1225511125167093612709 : Int) * 316027281943320205000 * (15205845602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G010082F01U / q11EdgeS003G010082Y) = N3.frac (1225511125167093612709) (76029228012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G010082F01AtanArgument = N3.frac (1225511125167093612709) (76029228012500000000) := rfl
  have hInt10 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1225511125167093612709 : Int) * 76029228012500000000 = (1225511125167093612709 : Int) * 76029228012500000000 := rfl
  have hBridge13 : (q11EdgeS003G010082F01U / q11EdgeS003G010082Y) = q11EdgeS003G010082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G010082F01LogK : Int := 4
def q11EdgeS003G010082F01LogDown : Rat := ((518684800671 : Rat) / 549755813888)
def q11EdgeS003G010082F01LogUp : Rat := ((1037369601343 : Rat) / 1099511627776)
def q11EdgeS003G010082F01LogY : Rat := ((-31071013217 : Rat) / 1068440614559)
theorem q11EdgeS003G010082F01LogK_exact : logRed q11EdgeS003G010082F01LogArgument = q11EdgeS003G010082F01LogK := by
  have hBridge1 : q11EdgeS003G010082F01LogArgument = N3.frac (1507657961420492502310718300658145286318681) (99873242932482800886878219161242025000000) := rfl
  have hInt2 : (99873242932482800886878219161242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-29245618613023218367185225906632258448279 : Int) * 1507657961420492502310718300658145286318681 + (441483508935416533728613136048115091076374 : Int) * 99873242932482800886878219161242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G010082F01LogArgument.num = (1507657961420492502310718300658145286318681 : Int) ∧ q11EdgeS003G010082F01LogArgument.den = (99873242932482800886878219161242025000000 : Nat) := N3.canonical hInt2 (-29245618613023218367185225906632258448279) (441483508935416533728613136048115091076374) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1507657961420492502310718300658145286318681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1507657961420492502310718300658145286318681 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1507657961420492502310718300658145286318681 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1507657961420492502310718300658145286318681 : Int) * 1 * (1597971886919724814190051506579872400000000 : Int) = (1507657961420492502310718300658145286318681 : Int) * 99873242932482800886878219161242025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G010082F01LogArgument / pow2z (4 : Int)) = N3.frac (1507657961420492502310718300658145286318681) (1597971886919724814190051506579872400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1597971886919724814190051506579872400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1597971886919724814190051506579872399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1507657961420492502310718300658145286318681 : Int) * 3 ≤ (4 : Int) * 1597971886919724814190051506579872400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1868913663417421749828051124345053741043957 rfl
  have hBridge42 : (q11EdgeS003G010082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1597971886919724814190051506579872400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1597971886919724814190051506579872399999999 rfl
  have hInt45 : (2 : Int) * 1597971886919724814190051506579872400000000 ≤ (1507657961420492502310718300658145286318681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1327030110422027878552051888814691058956043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G010082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G010082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G010082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1507657961420492502310718300658145286318681 : Int) - (Nat.log2 99873242932482800886878219161242025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G010082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G010082F01LogDown_exact : rdn (q11EdgeS003G010082F01LogArgument / pow2z q11EdgeS003G010082F01LogK) = q11EdgeS003G010082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G010082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G010082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F01LogArgument = N3.frac (1507657961420492502310718300658145286318681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1597971886919724814190051506579872400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1507657961420492502310718300658145286318681 : Int) * 1 * (1597971886919724814190051506579872400000000 : Int) = (1507657961420492502310718300658145286318681 : Int) * 99873242932482800886878219161242025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F01LogArgument / pow2z q11EdgeS003G010082F01LogK) = N3.frac (1507657961420492502310718300658145286318681) (1597971886919724814190051506579872400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1597971886919724814190051506579872400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1037369601342 : Int) * 1597971886919724814190051506579872400000000 ≤ (1507657961420492502310718300658145286318681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1253085566582564085221174404125768187283456 rfl
  have hInt18 : (1507657961420492502310718300658145286318681 : Int) * 1099511627776 < ((1037369601342 : Int)+1) * 1597971886919724814190051506579872400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344886320337160728968877102454104212716543 rfl
  have hBridge19 : (rdn (q11EdgeS003G010082F01LogArgument / pow2z q11EdgeS003G010082F01LogK)) = N3.frac (1037369601342) 1099511627776 := root129_rdn_cert (1037369601342 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082F01LogDown = N3.frac (518684800671) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1037369601342 : Int) * 549755813888 = (518684800671 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G010082F01LogArgument / pow2z q11EdgeS003G010082F01LogK)) = q11EdgeS003G010082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082F01LogUp_exact : rup (q11EdgeS003G010082F01LogArgument / pow2z q11EdgeS003G010082F01LogK) = q11EdgeS003G010082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G010082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G010082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F01LogArgument = N3.frac (1507657961420492502310718300658145286318681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1597971886919724814190051506579872400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1507657961420492502310718300658145286318681 : Int) * 1 * (1597971886919724814190051506579872400000000 : Int) = (1507657961420492502310718300658145286318681 : Int) * 99873242932482800886878219161242025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F01LogArgument / pow2z q11EdgeS003G010082F01LogK) = N3.frac (1507657961420492502310718300658145286318681) (1597971886919724814190051506579872400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1597971886919724814190051506579872400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1037369601343 : Int)-1) * 1597971886919724814190051506579872400000000 < (1507657961420492502310718300658145286318681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253085566582564085221174404125768187283455 rfl
  have hInt18 : (1507657961420492502310718300658145286318681 : Int) * 1099511627776 ≤ (1037369601343 : Int) * 1597971886919724814190051506579872400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344886320337160728968877102454104212716544 rfl
  have hBridge19 : (rup (q11EdgeS003G010082F01LogArgument / pow2z q11EdgeS003G010082F01LogK)) = N3.frac (1037369601343) 1099511627776 := root129_rup_cert (1037369601343 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082F01LogUp = N3.frac (1037369601343) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1037369601343 : Int) * 1099511627776 = (1037369601343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G010082F01LogArgument / pow2z q11EdgeS003G010082F01LogK)) = q11EdgeS003G010082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082F01LogY_exact : logCoordinate q11EdgeS003G010082F01LogDown = q11EdgeS003G010082F01LogY := by
  have hBridge1 : q11EdgeS003G010082F01LogDown = N3.frac (518684800671) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((518684800671 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-31071013217 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G010082F01LogDown - (1 : Rat)) = N3.frac (-31071013217) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((518684800671 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1068440614559 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G010082F01LogDown + (1 : Rat)) = N3.frac (1068440614559) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-31071013217 : Int) * 549755813888 * (1068440614559 : Int) = (-31071013217 : Int) * 549755813888 * (1068440614559 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G010082F01LogDown - (1 : Rat)) / (q11EdgeS003G010082F01LogDown + (1 : Rat))) = N3.frac (-31071013217) (1068440614559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G010082F01LogDown = ((q11EdgeS003G010082F01LogDown - (1 : Rat)) / (q11EdgeS003G010082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G010082F01LogDown = N3.frac (-31071013217) (1068440614559) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G010082F01LogY = N3.frac (-31071013217) (1068440614559) := rfl
  have hInt23 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-31071013217 : Int) * 1068440614559 = (-31071013217 : Int) * 1068440614559 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G010082F01LogDown = q11EdgeS003G010082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G010082F01LogH0 : Rat := ((6719386065056816159252179007461985369758076727556824716378884613487050573106540912807195672814100498206345436804399682803308 : Rat) / 6717491470142616991728989974146246033285103314211775017862216797321077451778596486649329059111419551493931455472057490779465)
def q11EdgeS003G010082F01LogH1 : Rat := ((1962481338845372275912724992145132558335772179089637933377820336189420277500210242358627604216437987 : Rat) / 5884456364011159433160304265606091438332806609068465117745753638126853352503715424399415275910832265)
def q11EdgeS003G010082F01LogH2 : Rat := ((1031568328624571263152187463343869936747702788745939004023340234535801806688 : Rat) / 5154725816007070181198310214673390959408723622243790310765367789852473861065)
def q11EdgeS003G010082F01LogH3 : Rat := ((129098891250499376736210918920213825419626858163055 : Rat) / 903097808685164896871595128103743933564409753157173)
def q11EdgeS003G010082F01LogH4 : Rat := ((12565907485992328528611092 : Rat) / 113014969337082146673683619)
def q11EdgeS003G010082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082F01LogP1 : Rat := ((965407862330988689089 : Rat) / 1141565346839213602764481)
def q11EdgeS003G010082F01LogP2 : Rat := ((932012340650489209468741947740854707649921 : Rat) / 1303171441104134050319762089615792111925555199361)
def q11EdgeS003G010082F01LogP3 : Rat := ((899772041453490019813964248566813096769715321852363691724411969 : Rat) / 1487655358154998609292441620396361027246384883764441648128533272684696641)
def q11EdgeS003G010082F01LogP4 : Rat := ((868647003124803540946560890775492258195492389148416886169723225719423913478691306241 : Rat) / 1698255804909425521835585646639564628667476654853813886795311295274705152237724509206180454808321)
def q11EdgeS003G010082F01LogP5 : Rat := ((838598646406936238480616016494951026422758580593839489334921022686520477025964926562701259930009634304449 : Rat) / 1938669976953136216949203455742062347268428084909603179758215525922388874972177918224914591374147056708205326254562046401)
def q11EdgeS003G010082F01LogP6 : Rat := ((809589726581380962607935302538855176650341910256177135475879194174893935713215559921463504752017515480222498927607858830456961 : Rat) / 2213118464647277187216923299852288101606742994034808491940452602847487714270557729274787181388474367717941047170922577439247319659088194196682881)
theorem q11EdgeS003G010082F01LogH6_exact : hsum (q11EdgeS003G010082F01LogY ^ 2) 6 0 = q11EdgeS003G010082F01LogH6 := by
  have hBridge1 : q11EdgeS003G010082F01LogY = N3.frac (-31071013217) (1068440614559) := rfl
  have hInt2 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31071013217 : Int) * (-31071013217 : Int) * (1141565346839213602764481 : Int) = (965407862330988689089 : Int) * 1068440614559 * 1068440614559 := rfl
  have hBridge6 : (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) = N3.frac (965407862330988689089) (1141565346839213602764481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F01LogY ^ 2) = (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) := pow_two q11EdgeS003G010082F01LogY
  have hBridge8 : (q11EdgeS003G010082F01LogY ^ 2) = N3.frac (965407862330988689089) (1141565346839213602764481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G010082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G010082F01LogH5_exact : hsum (q11EdgeS003G010082F01LogY ^ 2) 5 1 = q11EdgeS003G010082F01LogH5 := by
  have hBridge1 : q11EdgeS003G010082F01LogY = N3.frac (-31071013217) (1068440614559) := rfl
  have hInt2 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31071013217 : Int) * (-31071013217 : Int) * (1141565346839213602764481 : Int) = (965407862330988689089 : Int) * 1068440614559 * 1068440614559 := rfl
  have hBridge6 : (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) = N3.frac (965407862330988689089) (1141565346839213602764481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F01LogY ^ 2) = (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) := pow_two q11EdgeS003G010082F01LogY
  have hBridge8 : (q11EdgeS003G010082F01LogY ^ 2) = N3.frac (965407862330988689089) (1141565346839213602764481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (965407862330988689089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1141565346839213602764481 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G010082F01LogY ^ 2) * q11EdgeS003G010082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082F01LogY ^ 2) * q11EdgeS003G010082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082F01LogY ^ 2) * q11EdgeS003G010082F01LogH6)) = q11EdgeS003G010082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F01LogY ^ 2) 5 0 q11EdgeS003G010082F01LogH6 q11EdgeS003G010082F01LogH5 q11EdgeS003G010082F01LogH6_exact hBridge32
theorem q11EdgeS003G010082F01LogH4_exact : hsum (q11EdgeS003G010082F01LogY ^ 2) 4 2 = q11EdgeS003G010082F01LogH4 := by
  have hBridge1 : q11EdgeS003G010082F01LogY = N3.frac (-31071013217) (1068440614559) := rfl
  have hInt2 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31071013217 : Int) * (-31071013217 : Int) * (1141565346839213602764481 : Int) = (965407862330988689089 : Int) * 1068440614559 * 1068440614559 := rfl
  have hBridge6 : (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) = N3.frac (965407862330988689089) (1141565346839213602764481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F01LogY ^ 2) = (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) := pow_two q11EdgeS003G010082F01LogY
  have hBridge8 : (q11EdgeS003G010082F01LogY ^ 2) = N3.frac (965407862330988689089) (1141565346839213602764481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F01LogH4 = N3.frac (12565907485992328528611092) (113014969337082146673683619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12557218815231349630409291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (965407862330988689089 : Int) * (1 : Int) * (12557218815231349630409291 : Int) = (965407862330988689089 : Int) * 1141565346839213602764481 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G010082F01LogY ^ 2) * q11EdgeS003G010082F01LogH5) = N3.frac (965407862330988689089) (12557218815231349630409291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12557218815231349630409291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113014969337082146673683619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12557218815231349630409291 + (965407862330988689089 : Int) * 9) * (113014969337082146673683619 : Int) = (12565907485992328528611092 : Int) * 9 * 12557218815231349630409291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082F01LogY ^ 2) * q11EdgeS003G010082F01LogH5)) = N3.frac (12565907485992328528611092) (113014969337082146673683619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113014969337082146673683619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113014969337082146673683619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12565907485992328528611092 : Int) * 113014969337082146673683619 = (12565907485992328528611092 : Int) * 113014969337082146673683619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082F01LogY ^ 2) * q11EdgeS003G010082F01LogH5)) = q11EdgeS003G010082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F01LogY ^ 2) 4 1 q11EdgeS003G010082F01LogH5 q11EdgeS003G010082F01LogH4 q11EdgeS003G010082F01LogH5_exact hBridge32
theorem q11EdgeS003G010082F01LogH3_exact : hsum (q11EdgeS003G010082F01LogY ^ 2) 3 3 = q11EdgeS003G010082F01LogH3 := by
  have hBridge1 : q11EdgeS003G010082F01LogY = N3.frac (-31071013217) (1068440614559) := rfl
  have hInt2 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31071013217 : Int) * (-31071013217 : Int) * (1141565346839213602764481 : Int) = (965407862330988689089 : Int) * 1068440614559 * 1068440614559 := rfl
  have hBridge6 : (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) = N3.frac (965407862330988689089) (1141565346839213602764481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F01LogY ^ 2) = (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) := pow_two q11EdgeS003G010082F01LogY
  have hBridge8 : (q11EdgeS003G010082F01LogY ^ 2) = N3.frac (965407862330988689089) (1141565346839213602764481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F01LogH3 = N3.frac (129098891250499376736210918920213825419626858163055) (903097808685164896871595128103743933564409753157173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F01LogH4 = N3.frac (12565907485992328528611092) (113014969337082146673683619) := rfl
  have hInt19 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113014969337082146673683619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129013972669309270981656446871963419080629964736739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (965407862330988689089 : Int) * (12565907485992328528611092 : Int) * (129013972669309270981656446871963419080629964736739 : Int) = (12131225884300822079210292607200905570984775188 : Int) * 1141565346839213602764481 * 113014969337082146673683619 := rfl
  have hBridge23 : ((q11EdgeS003G010082F01LogY ^ 2) * q11EdgeS003G010082F01LogH4) = N3.frac (12131225884300822079210292607200905570984775188) (129013972669309270981656446871963419080629964736739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129013972669309270981656446871963419080629964736739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (903097808685164896871595128103743933564409753157173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129013972669309270981656446871963419080629964736739 + (12131225884300822079210292607200905570984775188 : Int) * 7) * (903097808685164896871595128103743933564409753157173 : Int) = (129098891250499376736210918920213825419626858163055 : Int) * 7 * 129013972669309270981656446871963419080629964736739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082F01LogY ^ 2) * q11EdgeS003G010082F01LogH4)) = N3.frac (129098891250499376736210918920213825419626858163055) (903097808685164896871595128103743933564409753157173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (903097808685164896871595128103743933564409753157173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (903097808685164896871595128103743933564409753157173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129098891250499376736210918920213825419626858163055 : Int) * 903097808685164896871595128103743933564409753157173 = (129098891250499376736210918920213825419626858163055 : Int) * 903097808685164896871595128103743933564409753157173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082F01LogY ^ 2) * q11EdgeS003G010082F01LogH4)) = q11EdgeS003G010082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F01LogY ^ 2) 3 2 q11EdgeS003G010082F01LogH4 q11EdgeS003G010082F01LogH3 q11EdgeS003G010082F01LogH4_exact hBridge32
theorem q11EdgeS003G010082F01LogH2_exact : hsum (q11EdgeS003G010082F01LogY ^ 2) 2 4 = q11EdgeS003G010082F01LogH2 := by
  have hBridge1 : q11EdgeS003G010082F01LogY = N3.frac (-31071013217) (1068440614559) := rfl
  have hInt2 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31071013217 : Int) * (-31071013217 : Int) * (1141565346839213602764481 : Int) = (965407862330988689089 : Int) * 1068440614559 * 1068440614559 := rfl
  have hBridge6 : (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) = N3.frac (965407862330988689089) (1141565346839213602764481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F01LogY ^ 2) = (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) := pow_two q11EdgeS003G010082F01LogY
  have hBridge8 : (q11EdgeS003G010082F01LogY ^ 2) = N3.frac (965407862330988689089) (1141565346839213602764481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F01LogH2 = N3.frac (1031568328624571263152187463343869936747702788745939004023340234535801806688) (5154725816007070181198310214673390959408723622243790310765367789852473861065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F01LogH3 = N3.frac (129098891250499376736210918920213825419626858163055) (903097808685164896871595128103743933564409753157173) := rfl
  have hInt19 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (903097808685164896871595128103743933564409753157173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1030945163201414036239662042934678191881744724448758062153073557970494772213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (965407862330988689089 : Int) * (129098891250499376736210918920213825419626858163055 : Int) * (1030945163201414036239662042934678191881744724448758062153073557970494772213 : Int) = (124633084631445382505084081838348973191612859436188374053335313061406895 : Int) * 1141565346839213602764481 * 903097808685164896871595128103743933564409753157173 := rfl
  have hBridge23 : ((q11EdgeS003G010082F01LogY ^ 2) * q11EdgeS003G010082F01LogH3) = N3.frac (124633084631445382505084081838348973191612859436188374053335313061406895) (1030945163201414036239662042934678191881744724448758062153073557970494772213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1030945163201414036239662042934678191881744724448758062153073557970494772213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5154725816007070181198310214673390959408723622243790310765367789852473861065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1030945163201414036239662042934678191881744724448758062153073557970494772213 + (124633084631445382505084081838348973191612859436188374053335313061406895 : Int) * 5) * (5154725816007070181198310214673390959408723622243790310765367789852473861065 : Int) = (1031568328624571263152187463343869936747702788745939004023340234535801806688 : Int) * 5 * 1030945163201414036239662042934678191881744724448758062153073557970494772213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082F01LogY ^ 2) * q11EdgeS003G010082F01LogH3)) = N3.frac (1031568328624571263152187463343869936747702788745939004023340234535801806688) (5154725816007070181198310214673390959408723622243790310765367789852473861065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5154725816007070181198310214673390959408723622243790310765367789852473861065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5154725816007070181198310214673390959408723622243790310765367789852473861065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1031568328624571263152187463343869936747702788745939004023340234535801806688 : Int) * 5154725816007070181198310214673390959408723622243790310765367789852473861065 = (1031568328624571263152187463343869936747702788745939004023340234535801806688 : Int) * 5154725816007070181198310214673390959408723622243790310765367789852473861065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082F01LogY ^ 2) * q11EdgeS003G010082F01LogH3)) = q11EdgeS003G010082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F01LogY ^ 2) 2 3 q11EdgeS003G010082F01LogH3 q11EdgeS003G010082F01LogH2 q11EdgeS003G010082F01LogH3_exact hBridge32
theorem q11EdgeS003G010082F01LogH1_exact : hsum (q11EdgeS003G010082F01LogY ^ 2) 1 5 = q11EdgeS003G010082F01LogH1 := by
  have hBridge1 : q11EdgeS003G010082F01LogY = N3.frac (-31071013217) (1068440614559) := rfl
  have hInt2 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31071013217 : Int) * (-31071013217 : Int) * (1141565346839213602764481 : Int) = (965407862330988689089 : Int) * 1068440614559 * 1068440614559 := rfl
  have hBridge6 : (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) = N3.frac (965407862330988689089) (1141565346839213602764481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F01LogY ^ 2) = (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) := pow_two q11EdgeS003G010082F01LogY
  have hBridge8 : (q11EdgeS003G010082F01LogY ^ 2) = N3.frac (965407862330988689089) (1141565346839213602764481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F01LogH1 = N3.frac (1962481338845372275912724992145132558335772179089637933377820336189420277500210242358627604216437987) (5884456364011159433160304265606091438332806609068465117745753638126853352503715424399415275910832265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F01LogH2 = N3.frac (1031568328624571263152187463343869936747702788745939004023340234535801806688) (5154725816007070181198310214673390959408723622243790310765367789852473861065) := rfl
  have hInt19 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5154725816007070181198310214673390959408723622243790310765367789852473861065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5884456364011159433160304265606091438332806609068465117745753638126853352503715424399415275910832265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (965407862330988689089 : Int) * (1031568328624571263152187463343869936747702788745939004023340234535801806688 : Int) * (5884456364011159433160304265606091438332806609068465117745753638126853352503715424399415275910832265 : Int) = (995884174985798192623570276435412224836642733482894129235790147135826665638434225489178912827232 : Int) * 1141565346839213602764481 * 5154725816007070181198310214673390959408723622243790310765367789852473861065 := rfl
  have hBridge23 : ((q11EdgeS003G010082F01LogY ^ 2) * q11EdgeS003G010082F01LogH2) = N3.frac (995884174985798192623570276435412224836642733482894129235790147135826665638434225489178912827232) (5884456364011159433160304265606091438332806609068465117745753638126853352503715424399415275910832265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5884456364011159433160304265606091438332806609068465117745753638126853352503715424399415275910832265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5884456364011159433160304265606091438332806609068465117745753638126853352503715424399415275910832265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5884456364011159433160304265606091438332806609068465117745753638126853352503715424399415275910832265 + (995884174985798192623570276435412224836642733482894129235790147135826665638434225489178912827232 : Int) * 3) * (5884456364011159433160304265606091438332806609068465117745753638126853352503715424399415275910832265 : Int) = (1962481338845372275912724992145132558335772179089637933377820336189420277500210242358627604216437987 : Int) * 3 * 5884456364011159433160304265606091438332806609068465117745753638126853352503715424399415275910832265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082F01LogY ^ 2) * q11EdgeS003G010082F01LogH2)) = N3.frac (1962481338845372275912724992145132558335772179089637933377820336189420277500210242358627604216437987) (5884456364011159433160304265606091438332806609068465117745753638126853352503715424399415275910832265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5884456364011159433160304265606091438332806609068465117745753638126853352503715424399415275910832265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5884456364011159433160304265606091438332806609068465117745753638126853352503715424399415275910832265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1962481338845372275912724992145132558335772179089637933377820336189420277500210242358627604216437987 : Int) * 5884456364011159433160304265606091438332806609068465117745753638126853352503715424399415275910832265 = (1962481338845372275912724992145132558335772179089637933377820336189420277500210242358627604216437987 : Int) * 5884456364011159433160304265606091438332806609068465117745753638126853352503715424399415275910832265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082F01LogY ^ 2) * q11EdgeS003G010082F01LogH2)) = q11EdgeS003G010082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F01LogY ^ 2) 1 4 q11EdgeS003G010082F01LogH2 q11EdgeS003G010082F01LogH1 q11EdgeS003G010082F01LogH2_exact hBridge32
theorem q11EdgeS003G010082F01LogH0_exact : hsum (q11EdgeS003G010082F01LogY ^ 2) 0 6 = q11EdgeS003G010082F01LogH0 := by
  have hBridge1 : q11EdgeS003G010082F01LogY = N3.frac (-31071013217) (1068440614559) := rfl
  have hInt2 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31071013217 : Int) * (-31071013217 : Int) * (1141565346839213602764481 : Int) = (965407862330988689089 : Int) * 1068440614559 * 1068440614559 := rfl
  have hBridge6 : (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) = N3.frac (965407862330988689089) (1141565346839213602764481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F01LogY ^ 2) = (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) := pow_two q11EdgeS003G010082F01LogY
  have hBridge8 : (q11EdgeS003G010082F01LogY ^ 2) = N3.frac (965407862330988689089) (1141565346839213602764481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F01LogH0 = N3.frac (6719386065056816159252179007461985369758076727556824716378884613487050573106540912807195672814100498206345436804399682803308) (6717491470142616991728989974146246033285103314211775017862216797321077451778596486649329059111419551493931455472057490779465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F01LogH1 = N3.frac (1962481338845372275912724992145132558335772179089637933377820336189420277500210242358627604216437987) (5884456364011159433160304265606091438332806609068465117745753638126853352503715424399415275910832265) := rfl
  have hInt19 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5884456364011159433160304265606091438332806609068465117745753638126853352503715424399415275910832265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6717491470142616991728989974146246033285103314211775017862216797321077451778596486649329059111419551493931455472057490779465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (965407862330988689089 : Int) * (1962481338845372275912724992145132558335772179089637933377820336189420277500210242358627604216437987 : Int) * (6717491470142616991728989974146246033285103314211775017862216797321077451778596486649329059111419551493931455472057490779465 : Int) = (1894594914199167523189033315739336472973413345049698516667816165973121327944426157866613702680946712413981332342192023843 : Int) * 1141565346839213602764481 * 5884456364011159433160304265606091438332806609068465117745753638126853352503715424399415275910832265 := rfl
  have hBridge23 : ((q11EdgeS003G010082F01LogY ^ 2) * q11EdgeS003G010082F01LogH1) = N3.frac (1894594914199167523189033315739336472973413345049698516667816165973121327944426157866613702680946712413981332342192023843) (6717491470142616991728989974146246033285103314211775017862216797321077451778596486649329059111419551493931455472057490779465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6717491470142616991728989974146246033285103314211775017862216797321077451778596486649329059111419551493931455472057490779465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6717491470142616991728989974146246033285103314211775017862216797321077451778596486649329059111419551493931455472057490779465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6717491470142616991728989974146246033285103314211775017862216797321077451778596486649329059111419551493931455472057490779465 + (1894594914199167523189033315739336472973413345049698516667816165973121327944426157866613702680946712413981332342192023843 : Int) * 1) * (6717491470142616991728989974146246033285103314211775017862216797321077451778596486649329059111419551493931455472057490779465 : Int) = (6719386065056816159252179007461985369758076727556824716378884613487050573106540912807195672814100498206345436804399682803308 : Int) * 1 * 6717491470142616991728989974146246033285103314211775017862216797321077451778596486649329059111419551493931455472057490779465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082F01LogY ^ 2) * q11EdgeS003G010082F01LogH1)) = N3.frac (6719386065056816159252179007461985369758076727556824716378884613487050573106540912807195672814100498206345436804399682803308) (6717491470142616991728989974146246033285103314211775017862216797321077451778596486649329059111419551493931455472057490779465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6717491470142616991728989974146246033285103314211775017862216797321077451778596486649329059111419551493931455472057490779465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6717491470142616991728989974146246033285103314211775017862216797321077451778596486649329059111419551493931455472057490779465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6719386065056816159252179007461985369758076727556824716378884613487050573106540912807195672814100498206345436804399682803308 : Int) * 6717491470142616991728989974146246033285103314211775017862216797321077451778596486649329059111419551493931455472057490779465 = (6719386065056816159252179007461985369758076727556824716378884613487050573106540912807195672814100498206345436804399682803308 : Int) * 6717491470142616991728989974146246033285103314211775017862216797321077451778596486649329059111419551493931455472057490779465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082F01LogY ^ 2) * q11EdgeS003G010082F01LogH1)) = q11EdgeS003G010082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F01LogY ^ 2) 0 5 q11EdgeS003G010082F01LogH1 q11EdgeS003G010082F01LogH0 q11EdgeS003G010082F01LogH1_exact hBridge32
theorem q11EdgeS003G010082F01LogP0_exact : (q11EdgeS003G010082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G010082F01LogP0 := by
  have hBridge1 : q11EdgeS003G010082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G010082F01LogP1_exact : (q11EdgeS003G010082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G010082F01LogP1 := by
  have hBridge1 : q11EdgeS003G010082F01LogP1 = N3.frac (965407862330988689089) (1141565346839213602764481) := rfl
  have hBridge2 : q11EdgeS003G010082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082F01LogY = N3.frac (-31071013217) (1068440614559) := rfl
  have hInt4 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31071013217 : Int) * (-31071013217 : Int) * (1141565346839213602764481 : Int) = (965407862330988689089 : Int) * 1068440614559 * 1068440614559 := rfl
  have hBridge8 : (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) = N3.frac (965407862330988689089) (1141565346839213602764481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F01LogY ^ 2) = (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) := pow_two q11EdgeS003G010082F01LogY
  have hBridge10 : (q11EdgeS003G010082F01LogY ^ 2) = N3.frac (965407862330988689089) (1141565346839213602764481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (965407862330988689089 : Int) * (1141565346839213602764481 : Int) = (965407862330988689089 : Int) * 1 * 1141565346839213602764481 := rfl
  have hBridge15 : (q11EdgeS003G010082F01LogP0 * (q11EdgeS003G010082F01LogY ^ 2)) = N3.frac (965407862330988689089) (1141565346839213602764481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (965407862330988689089 : Int) * 1141565346839213602764481 = (965407862330988689089 : Int) * 1141565346839213602764481 := rfl
  have hBridge19 : (q11EdgeS003G010082F01LogP0 * (q11EdgeS003G010082F01LogY ^ 2)) = q11EdgeS003G010082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F01LogY ^ 2) 0 q11EdgeS003G010082F01LogP0 q11EdgeS003G010082F01LogP1 q11EdgeS003G010082F01LogP0_exact hBridge19
theorem q11EdgeS003G010082F01LogP2_exact : (q11EdgeS003G010082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G010082F01LogP2 := by
  have hBridge1 : q11EdgeS003G010082F01LogP2 = N3.frac (932012340650489209468741947740854707649921) (1303171441104134050319762089615792111925555199361) := rfl
  have hBridge2 : q11EdgeS003G010082F01LogP1 = N3.frac (965407862330988689089) (1141565346839213602764481) := rfl
  have hBridge3 : q11EdgeS003G010082F01LogY = N3.frac (-31071013217) (1068440614559) := rfl
  have hInt4 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31071013217 : Int) * (-31071013217 : Int) * (1141565346839213602764481 : Int) = (965407862330988689089 : Int) * 1068440614559 * 1068440614559 := rfl
  have hBridge8 : (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) = N3.frac (965407862330988689089) (1141565346839213602764481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F01LogY ^ 2) = (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) := pow_two q11EdgeS003G010082F01LogY
  have hBridge10 : (q11EdgeS003G010082F01LogY ^ 2) = N3.frac (965407862330988689089) (1141565346839213602764481) := hBridge9.trans hBridge8
  have hInt11 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1303171441104134050319762089615792111925555199361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (965407862330988689089 : Int) * (965407862330988689089 : Int) * (1303171441104134050319762089615792111925555199361 : Int) = (932012340650489209468741947740854707649921 : Int) * 1141565346839213602764481 * 1141565346839213602764481 := rfl
  have hBridge15 : (q11EdgeS003G010082F01LogP1 * (q11EdgeS003G010082F01LogY ^ 2)) = N3.frac (932012340650489209468741947740854707649921) (1303171441104134050319762089615792111925555199361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1303171441104134050319762089615792111925555199361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1303171441104134050319762089615792111925555199361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (932012340650489209468741947740854707649921 : Int) * 1303171441104134050319762089615792111925555199361 = (932012340650489209468741947740854707649921 : Int) * 1303171441104134050319762089615792111925555199361 := rfl
  have hBridge19 : (q11EdgeS003G010082F01LogP1 * (q11EdgeS003G010082F01LogY ^ 2)) = q11EdgeS003G010082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F01LogY ^ 2) 1 q11EdgeS003G010082F01LogP1 q11EdgeS003G010082F01LogP2 q11EdgeS003G010082F01LogP1_exact hBridge19
theorem q11EdgeS003G010082F01LogP3_exact : (q11EdgeS003G010082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G010082F01LogP3 := by
  have hBridge1 : q11EdgeS003G010082F01LogP3 = N3.frac (899772041453490019813964248566813096769715321852363691724411969) (1487655358154998609292441620396361027246384883764441648128533272684696641) := rfl
  have hBridge2 : q11EdgeS003G010082F01LogP2 = N3.frac (932012340650489209468741947740854707649921) (1303171441104134050319762089615792111925555199361) := rfl
  have hBridge3 : q11EdgeS003G010082F01LogY = N3.frac (-31071013217) (1068440614559) := rfl
  have hInt4 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31071013217 : Int) * (-31071013217 : Int) * (1141565346839213602764481 : Int) = (965407862330988689089 : Int) * 1068440614559 * 1068440614559 := rfl
  have hBridge8 : (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) = N3.frac (965407862330988689089) (1141565346839213602764481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F01LogY ^ 2) = (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) := pow_two q11EdgeS003G010082F01LogY
  have hBridge10 : (q11EdgeS003G010082F01LogY ^ 2) = N3.frac (965407862330988689089) (1141565346839213602764481) := hBridge9.trans hBridge8
  have hInt11 : (1303171441104134050319762089615792111925555199361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1487655358154998609292441620396361027246384883764441648128533272684696641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (932012340650489209468741947740854707649921 : Int) * (965407862330988689089 : Int) * (1487655358154998609292441620396361027246384883764441648128533272684696641 : Int) = (899772041453490019813964248566813096769715321852363691724411969 : Int) * 1303171441104134050319762089615792111925555199361 * 1141565346839213602764481 := rfl
  have hBridge15 : (q11EdgeS003G010082F01LogP2 * (q11EdgeS003G010082F01LogY ^ 2)) = N3.frac (899772041453490019813964248566813096769715321852363691724411969) (1487655358154998609292441620396361027246384883764441648128533272684696641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1487655358154998609292441620396361027246384883764441648128533272684696641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1487655358154998609292441620396361027246384883764441648128533272684696641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (899772041453490019813964248566813096769715321852363691724411969 : Int) * 1487655358154998609292441620396361027246384883764441648128533272684696641 = (899772041453490019813964248566813096769715321852363691724411969 : Int) * 1487655358154998609292441620396361027246384883764441648128533272684696641 := rfl
  have hBridge19 : (q11EdgeS003G010082F01LogP2 * (q11EdgeS003G010082F01LogY ^ 2)) = q11EdgeS003G010082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F01LogY ^ 2) 2 q11EdgeS003G010082F01LogP2 q11EdgeS003G010082F01LogP3 q11EdgeS003G010082F01LogP2_exact hBridge19
theorem q11EdgeS003G010082F01LogP4_exact : (q11EdgeS003G010082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G010082F01LogP4 := by
  have hBridge1 : q11EdgeS003G010082F01LogP4 = N3.frac (868647003124803540946560890775492258195492389148416886169723225719423913478691306241) (1698255804909425521835585646639564628667476654853813886795311295274705152237724509206180454808321) := rfl
  have hBridge2 : q11EdgeS003G010082F01LogP3 = N3.frac (899772041453490019813964248566813096769715321852363691724411969) (1487655358154998609292441620396361027246384883764441648128533272684696641) := rfl
  have hBridge3 : q11EdgeS003G010082F01LogY = N3.frac (-31071013217) (1068440614559) := rfl
  have hInt4 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31071013217 : Int) * (-31071013217 : Int) * (1141565346839213602764481 : Int) = (965407862330988689089 : Int) * 1068440614559 * 1068440614559 := rfl
  have hBridge8 : (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) = N3.frac (965407862330988689089) (1141565346839213602764481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F01LogY ^ 2) = (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) := pow_two q11EdgeS003G010082F01LogY
  have hBridge10 : (q11EdgeS003G010082F01LogY ^ 2) = N3.frac (965407862330988689089) (1141565346839213602764481) := hBridge9.trans hBridge8
  have hInt11 : (1487655358154998609292441620396361027246384883764441648128533272684696641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1698255804909425521835585646639564628667476654853813886795311295274705152237724509206180454808321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (899772041453490019813964248566813096769715321852363691724411969 : Int) * (965407862330988689089 : Int) * (1698255804909425521835585646639564628667476654853813886795311295274705152237724509206180454808321 : Int) = (868647003124803540946560890775492258195492389148416886169723225719423913478691306241 : Int) * 1487655358154998609292441620396361027246384883764441648128533272684696641 * 1141565346839213602764481 := rfl
  have hBridge15 : (q11EdgeS003G010082F01LogP3 * (q11EdgeS003G010082F01LogY ^ 2)) = N3.frac (868647003124803540946560890775492258195492389148416886169723225719423913478691306241) (1698255804909425521835585646639564628667476654853813886795311295274705152237724509206180454808321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1698255804909425521835585646639564628667476654853813886795311295274705152237724509206180454808321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1698255804909425521835585646639564628667476654853813886795311295274705152237724509206180454808321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (868647003124803540946560890775492258195492389148416886169723225719423913478691306241 : Int) * 1698255804909425521835585646639564628667476654853813886795311295274705152237724509206180454808321 = (868647003124803540946560890775492258195492389148416886169723225719423913478691306241 : Int) * 1698255804909425521835585646639564628667476654853813886795311295274705152237724509206180454808321 := rfl
  have hBridge19 : (q11EdgeS003G010082F01LogP3 * (q11EdgeS003G010082F01LogY ^ 2)) = q11EdgeS003G010082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F01LogY ^ 2) 3 q11EdgeS003G010082F01LogP3 q11EdgeS003G010082F01LogP4 q11EdgeS003G010082F01LogP3_exact hBridge19
theorem q11EdgeS003G010082F01LogP5_exact : (q11EdgeS003G010082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G010082F01LogP5 := by
  have hBridge1 : q11EdgeS003G010082F01LogP5 = N3.frac (838598646406936238480616016494951026422758580593839489334921022686520477025964926562701259930009634304449) (1938669976953136216949203455742062347268428084909603179758215525922388874972177918224914591374147056708205326254562046401) := rfl
  have hBridge2 : q11EdgeS003G010082F01LogP4 = N3.frac (868647003124803540946560890775492258195492389148416886169723225719423913478691306241) (1698255804909425521835585646639564628667476654853813886795311295274705152237724509206180454808321) := rfl
  have hBridge3 : q11EdgeS003G010082F01LogY = N3.frac (-31071013217) (1068440614559) := rfl
  have hInt4 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31071013217 : Int) * (-31071013217 : Int) * (1141565346839213602764481 : Int) = (965407862330988689089 : Int) * 1068440614559 * 1068440614559 := rfl
  have hBridge8 : (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) = N3.frac (965407862330988689089) (1141565346839213602764481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F01LogY ^ 2) = (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) := pow_two q11EdgeS003G010082F01LogY
  have hBridge10 : (q11EdgeS003G010082F01LogY ^ 2) = N3.frac (965407862330988689089) (1141565346839213602764481) := hBridge9.trans hBridge8
  have hInt11 : (1698255804909425521835585646639564628667476654853813886795311295274705152237724509206180454808321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1938669976953136216949203455742062347268428084909603179758215525922388874972177918224914591374147056708205326254562046401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (868647003124803540946560890775492258195492389148416886169723225719423913478691306241 : Int) * (965407862330988689089 : Int) * (1938669976953136216949203455742062347268428084909603179758215525922388874972177918224914591374147056708205326254562046401 : Int) = (838598646406936238480616016494951026422758580593839489334921022686520477025964926562701259930009634304449 : Int) * 1698255804909425521835585646639564628667476654853813886795311295274705152237724509206180454808321 * 1141565346839213602764481 := rfl
  have hBridge15 : (q11EdgeS003G010082F01LogP4 * (q11EdgeS003G010082F01LogY ^ 2)) = N3.frac (838598646406936238480616016494951026422758580593839489334921022686520477025964926562701259930009634304449) (1938669976953136216949203455742062347268428084909603179758215525922388874972177918224914591374147056708205326254562046401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1938669976953136216949203455742062347268428084909603179758215525922388874972177918224914591374147056708205326254562046401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1938669976953136216949203455742062347268428084909603179758215525922388874972177918224914591374147056708205326254562046401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (838598646406936238480616016494951026422758580593839489334921022686520477025964926562701259930009634304449 : Int) * 1938669976953136216949203455742062347268428084909603179758215525922388874972177918224914591374147056708205326254562046401 = (838598646406936238480616016494951026422758580593839489334921022686520477025964926562701259930009634304449 : Int) * 1938669976953136216949203455742062347268428084909603179758215525922388874972177918224914591374147056708205326254562046401 := rfl
  have hBridge19 : (q11EdgeS003G010082F01LogP4 * (q11EdgeS003G010082F01LogY ^ 2)) = q11EdgeS003G010082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F01LogY ^ 2) 4 q11EdgeS003G010082F01LogP4 q11EdgeS003G010082F01LogP5 q11EdgeS003G010082F01LogP4_exact hBridge19
theorem q11EdgeS003G010082F01LogP6_exact : (q11EdgeS003G010082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G010082F01LogP6 := by
  have hBridge1 : q11EdgeS003G010082F01LogP6 = N3.frac (809589726581380962607935302538855176650341910256177135475879194174893935713215559921463504752017515480222498927607858830456961) (2213118464647277187216923299852288101606742994034808491940452602847487714270557729274787181388474367717941047170922577439247319659088194196682881) := rfl
  have hBridge2 : q11EdgeS003G010082F01LogP5 = N3.frac (838598646406936238480616016494951026422758580593839489334921022686520477025964926562701259930009634304449) (1938669976953136216949203455742062347268428084909603179758215525922388874972177918224914591374147056708205326254562046401) := rfl
  have hBridge3 : q11EdgeS003G010082F01LogY = N3.frac (-31071013217) (1068440614559) := rfl
  have hInt4 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31071013217 : Int) * (-31071013217 : Int) * (1141565346839213602764481 : Int) = (965407862330988689089 : Int) * 1068440614559 * 1068440614559 := rfl
  have hBridge8 : (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) = N3.frac (965407862330988689089) (1141565346839213602764481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F01LogY ^ 2) = (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) := pow_two q11EdgeS003G010082F01LogY
  have hBridge10 : (q11EdgeS003G010082F01LogY ^ 2) = N3.frac (965407862330988689089) (1141565346839213602764481) := hBridge9.trans hBridge8
  have hInt11 : (1938669976953136216949203455742062347268428084909603179758215525922388874972177918224914591374147056708205326254562046401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2213118464647277187216923299852288101606742994034808491940452602847487714270557729274787181388474367717941047170922577439247319659088194196682881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (838598646406936238480616016494951026422758580593839489334921022686520477025964926562701259930009634304449 : Int) * (965407862330988689089 : Int) * (2213118464647277187216923299852288101606742994034808491940452602847487714270557729274787181388474367717941047170922577439247319659088194196682881 : Int) = (809589726581380962607935302538855176650341910256177135475879194174893935713215559921463504752017515480222498927607858830456961 : Int) * 1938669976953136216949203455742062347268428084909603179758215525922388874972177918224914591374147056708205326254562046401 * 1141565346839213602764481 := rfl
  have hBridge15 : (q11EdgeS003G010082F01LogP5 * (q11EdgeS003G010082F01LogY ^ 2)) = N3.frac (809589726581380962607935302538855176650341910256177135475879194174893935713215559921463504752017515480222498927607858830456961) (2213118464647277187216923299852288101606742994034808491940452602847487714270557729274787181388474367717941047170922577439247319659088194196682881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2213118464647277187216923299852288101606742994034808491940452602847487714270557729274787181388474367717941047170922577439247319659088194196682881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2213118464647277187216923299852288101606742994034808491940452602847487714270557729274787181388474367717941047170922577439247319659088194196682881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (809589726581380962607935302538855176650341910256177135475879194174893935713215559921463504752017515480222498927607858830456961 : Int) * 2213118464647277187216923299852288101606742994034808491940452602847487714270557729274787181388474367717941047170922577439247319659088194196682881 = (809589726581380962607935302538855176650341910256177135475879194174893935713215559921463504752017515480222498927607858830456961 : Int) * 2213118464647277187216923299852288101606742994034808491940452602847487714270557729274787181388474367717941047170922577439247319659088194196682881 := rfl
  have hBridge19 : (q11EdgeS003G010082F01LogP5 * (q11EdgeS003G010082F01LogY ^ 2)) = q11EdgeS003G010082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F01LogY ^ 2) 5 q11EdgeS003G010082F01LogP5 q11EdgeS003G010082F01LogP6 q11EdgeS003G010082F01LogP5_exact hBridge19
def q11EdgeS003G010082F01LogPositive : QI := ⟨((46633224097 : Rat) / 17179869184), ((1492263171105 : Rat) / 549755813888)⟩
theorem q11EdgeS003G010082F01LogPositive_exact : logPos q11EdgeS003G010082F01LogArgument q11EdgeS003G010082F01LogK = q11EdgeS003G010082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G010082F01LogArgument q11EdgeS003G010082F01LogK q11EdgeS003G010082F01LogDown q11EdgeS003G010082F01LogUp q11EdgeS003G010082F01LogY q11EdgeS003G010082F01LogH0 q11EdgeS003G010082F01LogP6 q11EdgeS003G010082F01LogPositive
    q11EdgeS003G010082F01LogDown_exact q11EdgeS003G010082F01LogUp_exact q11EdgeS003G010082F01LogY_exact q11EdgeS003G010082F01LogH0_exact q11EdgeS003G010082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F01LogDown = N3.frac (518684800671) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G010082F01LogUp = N3.frac (1037369601343) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G010082F01LogY = N3.frac (-31071013217) (1068440614559) := rfl
  have hBridge7 : q11EdgeS003G010082F01LogH0 = N3.frac (6719386065056816159252179007461985369758076727556824716378884613487050573106540912807195672814100498206345436804399682803308) (6717491470142616991728989974146246033285103314211775017862216797321077451778596486649329059111419551493931455472057490779465) := rfl
  have hBridge8 : q11EdgeS003G010082F01LogP6 = N3.frac (809589726581380962607935302538855176650341910256177135475879194174893935713215559921463504752017515480222498927607858830456961) (2213118464647277187216923299852288101606742994034808491940452602847487714270557729274787181388474367717941047170922577439247319659088194196682881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (518684800671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 518684800670 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G010082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1068440614559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1068440614558 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-31071013217 : Int) * 1 < (0 : Int) * 1068440614559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31071013216 rfl
  have hBridge16 : q11EdgeS003G010082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G010082F01LogY) = N3.frac (31071013217) (1068440614559) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-31071013217) (1068440614559))
  have hInt18 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6717491470142616991728989974146246033285103314211775017862216797321077451778596486649329059111419551493931455472057490779465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7177240714654018098019477867953164633145951754696236578758950117315824737422361317798087378642022344053064270843586448900591060537230935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-31071013217 : Int) * (6719386065056816159252179007461985369758076727556824716378884613487050573106540912807195672814100498206345436804399682803308 : Int) * (7177240714654018098019477867953164633145951754696236578758950117315824737422361317798087378642022344053064270843586448900591060537230935 : Int) = (-208778133237505956740063630776901289048813834094418208881160600205374084815340757450983621322712124163735643860217140788132190479321836 : Int) * 1068440614559 * 6717491470142616991728989974146246033285103314211775017862216797321077451778596486649329059111419551493931455472057490779465 := rfl
  have hBridge22 : (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogH0) = N3.frac (-208778133237505956740063630776901289048813834094418208881160600205374084815340757450983621322712124163735643860217140788132190479321836) (7177240714654018098019477867953164633145951754696236578758950117315824737422361317798087378642022344053064270843586448900591060537230935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7177240714654018098019477867953164633145951754696236578758950117315824737422361317798087378642022344053064270843586448900591060537230935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7177240714654018098019477867953164633145951754696236578758950117315824737422361317798087378642022344053064270843586448900591060537230935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-208778133237505956740063630776901289048813834094418208881160600205374084815340757450983621322712124163735643860217140788132190479321836 : Int) * (7177240714654018098019477867953164633145951754696236578758950117315824737422361317798087378642022344053064270843586448900591060537230935 : Int) = (-417556266475011913480127261553802578097627668188836417762321200410748169630681514901967242645424248327471287720434281576264380958643672 : Int) * 1 * 7177240714654018098019477867953164633145951754696236578758950117315824737422361317798087378642022344053064270843586448900591060537230935 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogH0)) = N3.frac (-417556266475011913480127261553802578097627668188836417762321200410748169630681514901967242645424248327471287720434281576264380958643672) (7177240714654018098019477867953164633145951754696236578758950117315824737422361317798087378642022344053064270843586448900591060537230935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2213118464647277187216923299852288101606742994034808491940452602847487714270557729274787181388474367717941047170922577439247319659088194196682881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2364585652459607353076070429339344933203031919884918456166729177418980926784436894666041161466636960363975882809432526954197674702949712577085394694874664479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31071013217 : Int) * (809589726581380962607935302538855176650341910256177135475879194174893935713215559921463504752017515480222498927607858830456961 : Int) * (2364585652459607353076070429339344933203031919884918456166729177418980926784436894666041161466636960363975882809432526954197674702949712577085394694874664479 : Int) = (25154773094957504115303340574265662849751643281138707632264242026903438886118468983889848038133078530901495366280472107914198397380653537 : Int) * 1068440614559 * 2213118464647277187216923299852288101606742994034808491940452602847487714270557729274787181388474367717941047170922577439247319659088194196682881 := rfl
  have hBridge32 : ((-q11EdgeS003G010082F01LogY) * q11EdgeS003G010082F01LogP6) = N3.frac (25154773094957504115303340574265662849751643281138707632264242026903438886118468983889848038133078530901495366280472107914198397380653537) (2364585652459607353076070429339344933203031919884918456166729177418980926784436894666041161466636960363975882809432526954197674702949712577085394694874664479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1068440614559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-31071013217 : Int) * (-31071013217 : Int) * (1141565346839213602764481 : Int) = (965407862330988689089 : Int) * 1068440614559 * 1068440614559 := rfl
  have hBridge37 : (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) = N3.frac (965407862330988689089) (1141565346839213602764481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G010082F01LogY ^ 2) = (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogY) := pow_two q11EdgeS003G010082F01LogY
  have hBridge39 : (q11EdgeS003G010082F01LogY ^ 2) = N3.frac (965407862330988689089) (1141565346839213602764481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1141565346839213602764481 - (965407862330988689089 : Int) * 1) * (1141565346839213602764481 : Int) = (1140599938976882614075392 : Int) * 1 * 1141565346839213602764481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G010082F01LogY ^ 2)) = N3.frac (1140599938976882614075392) (1141565346839213602764481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2364585652459607353076070429339344933203031919884918456166729177418980926784436894666041161466636960363975882809432526954197674702949712577085394694874664479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1141565346839213602764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2362585951271795210745006122982834996385911713759945752448333789456288934074371110879593467643434400271630515841198856995148533522812797134440921021785571328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1140599938976882614075392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (25154773094957504115303340574265662849751643281138707632264242026903438886118468983889848038133078530901495366280472107914198397380653537 : Int) * 1141565346839213602764481 * (2362585951271795210745006122982834996385911713759945752448333789456288934074371110879593467643434400271630515841198856995148533522812797134440921021785571328 : Int) = (25154773094957504115303340574265662849751643281138707632264242026903438886118468983889848038133078530901495366280472107914198397380653537 : Int) * 2364585652459607353076070429339344933203031919884918456166729177418980926784436894666041161466636960363975882809432526954197674702949712577085394694874664479 * (1140599938976882614075392 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G010082F01LogY) * q11EdgeS003G010082F01LogP6) / ((1 : Rat) - (q11EdgeS003G010082F01LogY ^ 2))) = N3.frac (25154773094957504115303340574265662849751643281138707632264242026903438886118468983889848038133078530901495366280472107914198397380653537) (2362585951271795210745006122982834996385911713759945752448333789456288934074371110879593467643434400271630515841198856995148533522812797134440921021785571328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2362585951271795210745006122982834996385911713759945752448333789456288934074371110879593467643434400271630515841198856995148533522812797134440921021785571328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1181292975635897605372503061491417498192955856879972876224166894728144467037185555439796733821717200135815257920599428497574266761406398567220460510892785664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (25154773094957504115303340574265662849751643281138707632264242026903438886118468983889848038133078530901495366280472107914198397380653537 : Int) * (1181292975635897605372503061491417498192955856879972876224166894728144467037185555439796733821717200135815257920599428497574266761406398567220460510892785664 : Int) = (25154773094957504115303340574265662849751643281138707632264242026903438886118468983889848038133078530901495366280472107914198397380653537 : Int) * 1 * 2362585951271795210745006122982834996385911713759945752448333789456288934074371110879593467643434400271630515841198856995148533522812797134440921021785571328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G010082F01LogY) * q11EdgeS003G010082F01LogP6) / ((1 : Rat) - (q11EdgeS003G010082F01LogY ^ 2)))) = N3.frac (25154773094957504115303340574265662849751643281138707632264242026903438886118468983889848038133078530901495366280472107914198397380653537) (1181292975635897605372503061491417498192955856879972876224166894728144467037185555439796733821717200135815257920599428497574266761406398567220460510892785664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G010082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G010082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G010082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G010082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1037369601343 : Int) * 549755813888 - (518684800671 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G010082F01LogUp - q11EdgeS003G010082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1037369601342 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (518684800671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1037369601342 : Int) = (1 : Int) * 1099511627776 * (518684800671 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G010082F01LogUp - q11EdgeS003G010082F01LogDown) / q11EdgeS003G010082F01LogDown) = N3.frac (1) (1037369601342) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7177240714654018098019477867953164633145951754696236578758950117315824737422361317798087378642022344053064270843586448900591060537230935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1181292975635897605372503061491417498192955856879972876224166894728144467037185555439796733821717200135815257920599428497574266761406398567220460510892785664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (454797795619820578068413678674195736804288004898789557346304254470335619809316438844321742521361122052288874299430779971566092703141463448379877296693722480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-417556266475011913480127261553802578097627668188836417762321200410748169630681514901967242645424248327471287720434281576264380958643672 : Int) * 1181292975635897605372503061491417498192955856879972876224166894728144467037185555439796733821717200135815257920599428497574266761406398567220460510892785664 - (25154773094957504115303340574265662849751643281138707632264242026903438886118468983889848038133078530901495366280472107914198397380653537 : Int) * 7177240714654018098019477867953164633145951754696236578758950117315824737422361317798087378642022344053064270843586448900591060537230935) * (454797795619820578068413678674195736804288004898789557346304254470335619809316438844321742521361122052288874299430779971566092703141463448379877296693722480640 : Int) = (-26459147336711862464260427892895842347882252505441465644866447690278961159931471201515191300217383232982801698756602311460984200367399707650395072277811151713 : Int) * 7177240714654018098019477867953164633145951754696236578758950117315824737422361317798087378642022344053064270843586448900591060537230935 * 1181292975635897605372503061491417498192955856879972876224166894728144467037185555439796733821717200135815257920599428497574266761406398567220460510892785664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082F01LogY) * q11EdgeS003G010082F01LogP6) / ((1 : Rat) - (q11EdgeS003G010082F01LogY ^ 2))))) = N3.frac (-26459147336711862464260427892895842347882252505441465644866447690278961159931471201515191300217383232982801698756602311460984200367399707650395072277811151713) (454797795619820578068413678674195736804288004898789557346304254470335619809316438844321742521361122052288874299430779971566092703141463448379877296693722480640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G010082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (454797795619820578068413678674195736804288004898789557346304254470335619809316438844321742521361122052288874299430779971566092703141463448379877296693722480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (43372897684080179030267112605495046310833740701559978232031274268182336789065975078994917156349289136151206426566198346287354727090975136602390031499264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-26459147336711862464260427892895842347882252505441465644866447690278961159931471201515191300217383232982801698756602311460984200367399707650395072277811151713 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 454797795619820578068413678674195736804288004898789557346304254470335619809316438844321742521361122052288874299430779971566092703141463448379877296693722480640) * (43372897684080179030267112605495046310833740701559978232031274268182336789065975078994917156349289136151206426566198346287354727090975136602390031499264000000000000000000000 : Int) = (117731866044837536837972886031251012667282724592422921124365538003002391595921533048312929116921044049666711639747225165286124606651861131336685725175892056840374199181935727 : Int) * 454797795619820578068413678674195736804288004898789557346304254470335619809316438844321742521361122052288874299430779971566092703141463448379877296693722480640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082F01LogY) * q11EdgeS003G010082F01LogP6) / ((1 : Rat) - (q11EdgeS003G010082F01LogY ^ 2))))) + ((q11EdgeS003G010082F01LogK : Rat) * L2.lo)) = N3.frac (117731866044837536837972886031251012667282724592422921124365538003002391595921533048312929116921044049666711639747225165286124606651861131336685725175892056840374199181935727) (43372897684080179030267112605495046310833740701559978232031274268182336789065975078994917156349289136151206426566198346287354727090975136602390031499264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7177240714654018098019477867953164633145951754696236578758950117315824737422361317798087378642022344053064270843586448900591060537230935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1181292975635897605372503061491417498192955856879972876224166894728144467037185555439796733821717200135815257920599428497574266761406398567220460510892785664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (454797795619820578068413678674195736804288004898789557346304254470335619809316438844321742521361122052288874299430779971566092703141463448379877296693722480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-417556266475011913480127261553802578097627668188836417762321200410748169630681514901967242645424248327471287720434281576264380958643672 : Int) * 1181292975635897605372503061491417498192955856879972876224166894728144467037185555439796733821717200135815257920599428497574266761406398567220460510892785664 + (25154773094957504115303340574265662849751643281138707632264242026903438886118468983889848038133078530901495366280472107914198397380653537 : Int) * 7177240714654018098019477867953164633145951754696236578758950117315824737422361317798087378642022344053064270843586448900591060537230935) * (454797795619820578068413678674195736804288004898789557346304254470335619809316438844321742521361122052288874299430779971566092703141463448379877296693722480640 : Int) = (-26459147336711862444891252609778564179098680263256905250557682363802156283088004840799543357906162115387618709394131842666832768331436184556462306294707928223 : Int) * 7177240714654018098019477867953164633145951754696236578758950117315824737422361317798087378642022344053064270843586448900591060537230935 * 1181292975635897605372503061491417498192955856879972876224166894728144467037185555439796733821717200135815257920599428497574266761406398567220460510892785664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082F01LogY) * q11EdgeS003G010082F01LogP6) / ((1 : Rat) - (q11EdgeS003G010082F01LogY ^ 2))))) = N3.frac (-26459147336711862444891252609778564179098680263256905250557682363802156283088004840799543357906162115387618709394131842666832768331436184556462306294707928223) (454797795619820578068413678674195736804288004898789557346304254470335619809316438844321742521361122052288874299430779971566092703141463448379877296693722480640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (454797795619820578068413678674195736804288004898789557346304254470335619809316438844321742521361122052288874299430779971566092703141463448379877296693722480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1037369601342 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (151599265206606859356137892891398578934762668299596519115434751490111873269772146281440580840453707350762958099810259990522030901047154482793292432231240826880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-26459147336711862444891252609778564179098680263256905250557682363802156283088004840799543357906162115387618709394131842666832768331436184556462306294707928223 : Int) * 1037369601342 + (1 : Int) * 454797795619820578068413678674195736804288004898789557346304254470335619809316438844321742521361122052288874299430779971566092703141463448379877296693722480640) * (151599265206606859356137892891398578934762668299596519115434751490111873269772146281440580840453707350762958099810259990522030901047154482793292432231240826880 : Int) = (-8819715778757816007165428259266699918359804716805619911341619629913080863447507009508603558654761603392351220836815284411981695497136796285861417979838338101 : Int) * 454797795619820578068413678674195736804288004898789557346304254470335619809316438844321742521361122052288874299430779971566092703141463448379877296693722480640 * 1037369601342 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082F01LogY) * q11EdgeS003G010082F01LogP6) / ((1 : Rat) - (q11EdgeS003G010082F01LogY ^ 2))))) + ((q11EdgeS003G010082F01LogUp - q11EdgeS003G010082F01LogDown) / q11EdgeS003G010082F01LogDown)) = N3.frac (-8819715778757816007165428259266699918359804716805619911341619629913080863447507009508603558654761603392351220836815284411981695497136796285861417979838338101) (151599265206606859356137892891398578934762668299596519115434751490111873269772146281440580840453707350762958099810259990522030901047154482793292432231240826880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G010082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (151599265206606859356137892891398578934762668299596519115434751490111873269772146281440580840453707350762958099810259990522030901047154482793292432231240826880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14457632561360059676755704201831682103611246900519992744010424756060778929688658359664972385449763045383735475522066115429118242363658378867463343833088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8819715778757816007165428259266699918359804716805619911341619629913080863447507009508603558654761603392351220836815284411981695497136796285861417979838338101 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 151599265206606859356137892891398578934762668299596519115434751490111873269772146281440580840453707350762958099810259990522030901047154482793292432231240826880) * (14457632561360059676755704201831682103611246900519992744010424756060778929688658359664972385449763045383735475522066115429118242363658378867463343833088000000000000000000000 : Int) = (39243955348293115765848983247395376952208296308262060746100296166435789569213369419337860829688274734255989495910881827531968071191137053655117063483277126475589805348738011 : Int) * 151599265206606859356137892891398578934762668299596519115434751490111873269772146281440580840453707350762958099810259990522030901047154482793292432231240826880 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082F01LogY) * q11EdgeS003G010082F01LogP6) / ((1 : Rat) - (q11EdgeS003G010082F01LogY ^ 2))))) + ((q11EdgeS003G010082F01LogUp - q11EdgeS003G010082F01LogDown) / q11EdgeS003G010082F01LogDown)) + ((q11EdgeS003G010082F01LogK : Rat) * L2.hi)) = N3.frac (39243955348293115765848983247395376952208296308262060746100296166435789569213369419337860829688274734255989495910881827531968071191137053655117063483277126475589805348738011) (14457632561360059676755704201831682103611246900519992744010424756060778929688658359664972385449763045383735475522066115429118242363658378867463343833088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (43372897684080179030267112605495046310833740701559978232031274268182336789065975078994917156349289136151206426566198346287354727090975136602390031499264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2984526342208 : Int) * 43372897684080179030267112605495046310833740701559978232031274268182336789065975078994917156349289136151206426566198346287354727090975136602390031499264000000000000000000000 ≤ (117731866044837536837972886031251012667282724592422921124365538003002391595921533048312929116921044049666711639747225165286124606651861131336685725175892056840374199181935727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35652055989041782697554256316235276562498568895607131439686304987640993418343990309234619980092889813719134645720174517549440964099986812027771165293639139482598768379953152 rfl
  have hInt115 : (117731866044837536837972886031251012667282724592422921124365538003002391595921533048312929116921044049666711639747225165286124606651861131336685725175892056840374199181935727 : Int) * 1099511627776 < ((2984526342208 : Int)+1) * 43372897684080179030267112605495046310833740701559978232031274268182336789065975078994917156349289136151206426566198346287354727090975136602390031499264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7720841695038396332712856289259769748335171805952846792344969280541343370721984769760297176256399322432071780846023828737913762990988324574618866205624860517401231620046847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082F01LogY) * q11EdgeS003G010082F01LogP6) / ((1 : Rat) - (q11EdgeS003G010082F01LogY ^ 2))))) + ((q11EdgeS003G010082F01LogK : Rat) * L2.lo))) = N3.frac (2984526342208) 1099511627776 := root129_rdn_cert (2984526342208 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14457632561360059676755704201831682103611246900519992744010424756060778929688658359664972385449763045383735475522066115429118242363658378867463343833088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2984526342210 : Int)-1) * 14457632561360059676755704201831682103611246900519992744010424756060778929688658359664972385449763045383735475522066115429118242363658378867463343833088000000000000000000000 < (39243955348293115765848983247395376952208296308262060746100296166435789569213369419337860829688274734255989495910881827531968071191137053655117063483277126475589805348738011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12750081589767679369563358399096369986427444172275791543009962718524096754241316708930304557996337385828135873324060340461665215681335409776935820872180808661921821974593535 rfl
  have hInt119 : (39243955348293115765848983247395376952208296308262060746100296166435789569213369419337860829688274734255989495910881827531968071191137053655117063483277126475589805348738011 : Int) * 1099511627776 ≤ (2984526342210 : Int) * 14457632561360059676755704201831682103611246900519992744010424756060778929688658359664972385449763045383735475522066115429118242363658378867463343833088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1707550971592380307192345802735312117183802728244201201000462037536682175447341650734667827453425659555599602198005774967453026682322969090527522960907191338078178025406464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082F01LogY) * q11EdgeS003G010082F01LogP6) / ((1 : Rat) - (q11EdgeS003G010082F01LogY ^ 2))))) + ((q11EdgeS003G010082F01LogUp - q11EdgeS003G010082F01LogDown) / q11EdgeS003G010082F01LogDown)) + ((q11EdgeS003G010082F01LogK : Rat) * L2.hi))) = N3.frac (2984526342210) 1099511627776 := root129_rup_cert (2984526342210 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G010082F01LogPositive.lo = N3.frac (46633224097) (17179869184) := rfl
  have hBridge122 : q11EdgeS003G010082F01LogPositive.hi = N3.frac (1492263171105) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2984526342208 : Int) * 17179869184 = (46633224097 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082F01LogY) * q11EdgeS003G010082F01LogP6) / ((1 : Rat) - (q11EdgeS003G010082F01LogY ^ 2))))) + ((q11EdgeS003G010082F01LogK : Rat) * L2.lo))) = q11EdgeS003G010082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2984526342210 : Int) * 549755813888 = (1492263171105 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G010082F01LogY * q11EdgeS003G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082F01LogY) * q11EdgeS003G010082F01LogP6) / ((1 : Rat) - (q11EdgeS003G010082F01LogY ^ 2))))) + ((q11EdgeS003G010082F01LogUp - q11EdgeS003G010082F01LogDown) / q11EdgeS003G010082F01LogDown)) + ((q11EdgeS003G010082F01LogK : Rat) * L2.hi))) = q11EdgeS003G010082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G010082F01LogValue : QI := ⟨((46633224097 : Rat) / 17179869184), ((1492263171105 : Rat) / 549755813888)⟩
theorem q11EdgeS003G010082F01LogValue_exact : logI q11EdgeS003G010082F01LogArgument = q11EdgeS003G010082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G010082F01LogArgument q11EdgeS003G010082F01LogK q11EdgeS003G010082F01LogPositive q11EdgeS003G010082F01LogValue q11EdgeS003G010082F01LogK_exact q11EdgeS003G010082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F01LogArgument = N3.frac (1507657961420492502310718300658145286318681) (99873242932482800886878219161242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99873242932482800886878219161242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99873242932482800886878219161242024999999 rfl
  have hInt7 : (0 : Int) * 99873242932482800886878219161242025000000 < (1507657961420492502310718300658145286318681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1507657961420492502310718300658145286318680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G010082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082F01LogPositive.lo = N3.frac (46633224097) (17179869184) := rfl
  have hBridge10 : q11EdgeS003G010082F01LogPositive.hi = N3.frac (1492263171105) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G010082F01LogValue.lo = N3.frac (46633224097) (17179869184) := rfl
  have hBridge12 : q11EdgeS003G010082F01LogValue.hi = N3.frac (1492263171105) (549755813888) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (46633224097 : Int) * 17179869184 = (46633224097 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS003G010082F01LogPositive.lo = q11EdgeS003G010082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1492263171105 : Int) * 549755813888 = (1492263171105 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G010082F01LogPositive.hi = q11EdgeS003G010082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G010082F01AtanMagnitude : Rat := ((1225511125167093612709 : Rat) / 76029228012500000000)
def q11EdgeS003G010082F01AtanReduced : Rat := ((76029228012500000000 : Rat) / 1225511125167093612709)
def q11EdgeS003G010082F01AtanRatio : Rat := ((76029228012500000000 : Rat) / 1225511125167093612709)
def q11EdgeS003G010082F01AtanDown : Rat := ((532909153 : Rat) / 8589934592)
def q11EdgeS003G010082F01AtanUp : Rat := ((68212371585 : Rat) / 1099511627776)
def q11EdgeS003G010082F01AtanIndex : Nat := 0
theorem q11EdgeS003G010082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G010082F01AtanArgument = q11EdgeS003G010082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G010082F01AtanArgument = N3.frac (1225511125167093612709) (76029228012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt5 : (0 : Int) * 76029228012500000000 ≤ (1225511125167093612709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1225511125167093612709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G010082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G010082F01AtanMagnitude = N3.frac (1225511125167093612709) (76029228012500000000) := rfl
  have hInt8 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1225511125167093612709 : Int) * 76029228012500000000 = (1225511125167093612709 : Int) * 76029228012500000000 := rfl
  have hBridge11 : q11EdgeS003G010082F01AtanArgument = q11EdgeS003G010082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G010082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G010082F01AtanMagnitude = q11EdgeS003G010082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G010082F01AtanMagnitude = N3.frac (1225511125167093612709) (76029228012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt5 : (1 : Int) * 76029228012500000000 < (1225511125167093612709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1149481897154593612708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G010082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1225511125167093612709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1225511125167093612709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 76029228012500000000 * (1225511125167093612709 : Int) = (76029228012500000000 : Int) * 1 * (1225511125167093612709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G010082F01AtanMagnitude) = N3.frac (76029228012500000000) (1225511125167093612709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G010082F01AtanReduced = N3.frac (76029228012500000000) (1225511125167093612709) := rfl
  have hInt14 : (1225511125167093612709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1225511125167093612709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (76029228012500000000 : Int) * 1225511125167093612709 = (76029228012500000000 : Int) * 1225511125167093612709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G010082F01AtanMagnitude) = q11EdgeS003G010082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G010082F01AtanIndex_exact : atIdx q11EdgeS003G010082F01AtanReduced = q11EdgeS003G010082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G010082F01AtanReduced = N3.frac (76029228012500000000) (1225511125167093612709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1225511125167093612709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1225511125167093612708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (76029228012500000000 : Int) * 8 < (1 : Int) * 1225511125167093612709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 617277301067093612708 rfl
  have hBridge13 : q11EdgeS003G010082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G010082F01AtanIndex]
theorem q11EdgeS003G010082F01AtanRatio_exact : (q11EdgeS003G010082F01AtanReduced - (q11EdgeS003G010082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G010082F01AtanReduced * ((q11EdgeS003G010082F01AtanIndex : Rat) / 4)) = q11EdgeS003G010082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G010082F01AtanReduced = N3.frac (76029228012500000000) (1225511125167093612709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G010082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G010082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G010082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G010082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1225511125167093612709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1225511125167093612709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((76029228012500000000 : Int) * 1 - (0 : Int) * 1225511125167093612709) * (1225511125167093612709 : Int) = (76029228012500000000 : Int) * 1225511125167093612709 * 1 := rfl
  have hBridge16 : (q11EdgeS003G010082F01AtanReduced - ((q11EdgeS003G010082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (76029228012500000000) (1225511125167093612709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1225511125167093612709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76029228012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1225511125167093612709 * 1 := rfl
  have hBridge22 : (q11EdgeS003G010082F01AtanReduced * ((q11EdgeS003G010082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G010082F01AtanReduced * ((q11EdgeS003G010082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1225511125167093612709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1225511125167093612709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (76029228012500000000 : Int) * 1 * (1225511125167093612709 : Int) = (76029228012500000000 : Int) * 1225511125167093612709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082F01AtanReduced - ((q11EdgeS003G010082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082F01AtanReduced * ((q11EdgeS003G010082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (76029228012500000000) (1225511125167093612709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G010082F01AtanRatio = N3.frac (76029228012500000000) (1225511125167093612709) := rfl
  have hInt35 : (1225511125167093612709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1225511125167093612709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (76029228012500000000 : Int) * 1225511125167093612709 = (76029228012500000000 : Int) * 1225511125167093612709 := rfl
  have hBridge38 : ((q11EdgeS003G010082F01AtanReduced - ((q11EdgeS003G010082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082F01AtanReduced * ((q11EdgeS003G010082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G010082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G010082F01AtanDown_exact : rdn q11EdgeS003G010082F01AtanRatio = q11EdgeS003G010082F01AtanDown := by
  have hBridge1 : q11EdgeS003G010082F01AtanRatio = N3.frac (76029228012500000000) (1225511125167093612709) := rfl
  have hInt2 : 0 < (1225511125167093612709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68212371584 : Int) * 1225511125167093612709 ≤ (76029228012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 352808675780707138944 rfl
  have hInt4 : (76029228012500000000 : Int) * 1099511627776 < ((68212371584 : Int)+1) * 1225511125167093612709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872702449386386473764 rfl
  have hBridge5 : (rdn q11EdgeS003G010082F01AtanRatio) = N3.frac (68212371584) 1099511627776 := root129_rdn_cert (68212371584 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082F01AtanDown = N3.frac (532909153) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68212371584 : Int) * 8589934592 = (532909153 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G010082F01AtanRatio) = q11EdgeS003G010082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G010082F01AtanUp_exact : rup q11EdgeS003G010082F01AtanRatio = q11EdgeS003G010082F01AtanUp := by
  have hBridge1 : q11EdgeS003G010082F01AtanRatio = N3.frac (76029228012500000000) (1225511125167093612709) := rfl
  have hInt2 : 0 < (1225511125167093612709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68212371585 : Int)-1) * 1225511125167093612709 < (76029228012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 352808675780707138943 rfl
  have hInt4 : (76029228012500000000 : Int) * 1099511627776 ≤ (68212371585 : Int) * 1225511125167093612709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 872702449386386473765 rfl
  have hBridge5 : (rup q11EdgeS003G010082F01AtanRatio) = N3.frac (68212371585) 1099511627776 := root129_rup_cert (68212371585 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082F01AtanUp = N3.frac (68212371585) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68212371585 : Int) * 1099511627776 = (68212371585 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G010082F01AtanRatio) = q11EdgeS003G010082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G010082F01AtanH0 : Rat := ((1081303285516673769636370173282177760197573518478006181697473873953922965788783697190841878044515334931 : Rat) / (495 * 2 ^ 330))
def q11EdgeS003G010082F01AtanH1 : Rat := ((4879793952074204341078000813186135116687989787082940891824700052949071211561654061 : Rat) / (495 * 2 ^ 264))
def q11EdgeS003G010082F01AtanH2 : Rat := ((39662704413352769235107254025413812836648934483566545391978131 : Rat) / (495 * 2 ^ 198))
def q11EdgeS003G010082F01AtanH3 : Rat := ((537398821166118413027553211433626077976255 : Rat) / (693 * 2 ^ 132))
def q11EdgeS003G010082F01AtanH4 : Rat := ((809100809755059674423 : Rat) / (99 * 2 ^ 66))
def q11EdgeS003G010082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082F01AtanP1 : Rat := ((283992165351177409 : Rat) / (1 * 2 ^ 66))
def q11EdgeS003G010082F01AtanP2 : Rat := ((80651549980850490485326542591953281 : Rat) / (1 * 2 ^ 132))
def q11EdgeS003G010082F01AtanP3 : Rat := ((22904408317990441688348860427669651596413662470628929 : Rat) / (1 * 2 ^ 198))
def q11EdgeS003G010082F01AtanP4 : Rat := ((6504672514313624752170379547016668554752882396174422136977290886664961 : Rat) / (1 * 2 ^ 264))
def q11EdgeS003G010082F01AtanP5 : Rat := ((1847276032240213822336628690294444009819599454549853735474352472874680009448878655066049 : Rat) / (1 * 2 ^ 330))
def q11EdgeS003G010082F01AtanP6 : Rat := ((524611920397229734178223296291997231072615602994449556637329556897638636942480413496848197547584811687041 : Rat) / (1 * 2 ^ 396))
theorem q11EdgeS003G010082F01AtanH6_exact : hsum (-q11EdgeS003G010082F01AtanDown ^ 2) 6 0 = q11EdgeS003G010082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G010082F01AtanDown = N3.frac (532909153) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (532909153 : Int) * (532909153 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (283992165351177409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F01AtanDown ^ 2) = (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) := pow_two q11EdgeS003G010082F01AtanDown
  have hBridge8 : (q11EdgeS003G010082F01AtanDown ^ 2) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F01AtanDown ^ 2)) = N3.frac (-283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G010082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G010082F01AtanH5_exact : hsum (-q11EdgeS003G010082F01AtanDown ^ 2) 5 1 = q11EdgeS003G010082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G010082F01AtanDown = N3.frac (532909153) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (532909153 : Int) * (532909153 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (283992165351177409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F01AtanDown ^ 2) = (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) := pow_two q11EdgeS003G010082F01AtanDown
  have hBridge8 : (q11EdgeS003G010082F01AtanDown ^ 2) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F01AtanDown ^ 2)) = N3.frac (-283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-283992165351177409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F01AtanDown ^ 2)) * q11EdgeS003G010082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082F01AtanDown ^ 2)) * q11EdgeS003G010082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082F01AtanDown ^ 2)) * q11EdgeS003G010082F01AtanH6)) = q11EdgeS003G010082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F01AtanDown ^ 2) 5 0 q11EdgeS003G010082F01AtanH6 q11EdgeS003G010082F01AtanH5 q11EdgeS003G010082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b9d9b1dd02549a21 : q11EdgeS003G010082F01AtanH4 = N3.frac (809100809755059674423) (((99 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS003G010082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F01AtanH4_exact : hsum (-q11EdgeS003G010082F01AtanDown ^ 2) 4 2 = q11EdgeS003G010082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G010082F01AtanDown = N3.frac (532909153) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (532909153 : Int) * (532909153 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (283992165351177409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F01AtanDown ^ 2) = (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) := pow_two q11EdgeS003G010082F01AtanDown
  have hBridge8 : (q11EdgeS003G010082F01AtanDown ^ 2) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F01AtanDown ^ 2)) = N3.frac (-283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F01AtanH4 = N3.frac (809100809755059674423) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_b9d9b1dd02549a21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-283992165351177409 : Int) * (1 : Int) * (((11 * 2 ^ 66 : Nat) : Int) : Int) = (-283992165351177409 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F01AtanDown ^ 2)) * q11EdgeS003G010082F01AtanH5) = N3.frac (-283992165351177409) (((11 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 66 : Nat) : Int) + (-283992165351177409 : Int) * 9) * (((99 * 2 ^ 66 : Nat) : Int) : Int) = (809100809755059674423 : Int) * 9 * ((11 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082F01AtanDown ^ 2)) * q11EdgeS003G010082F01AtanH5)) = N3.frac (809100809755059674423) (((99 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (809100809755059674423 : Int) * ((99 * 2 ^ 66 : Nat) : Int) = (809100809755059674423 : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082F01AtanDown ^ 2)) * q11EdgeS003G010082F01AtanH5)) = q11EdgeS003G010082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F01AtanDown ^ 2) 4 1 q11EdgeS003G010082F01AtanH5 q11EdgeS003G010082F01AtanH4 q11EdgeS003G010082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_29ca7045a1774792 : q11EdgeS003G010082F01AtanH3 = N3.frac (537398821166118413027553211433626077976255) (((693 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS003G010082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F01AtanH3_exact : hsum (-q11EdgeS003G010082F01AtanDown ^ 2) 3 3 = q11EdgeS003G010082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G010082F01AtanDown = N3.frac (532909153) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (532909153 : Int) * (532909153 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (283992165351177409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F01AtanDown ^ 2) = (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) := pow_two q11EdgeS003G010082F01AtanDown
  have hBridge8 : (q11EdgeS003G010082F01AtanDown ^ 2) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F01AtanDown ^ 2)) = N3.frac (-283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F01AtanH3 = N3.frac (537398821166118413027553211433626077976255) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_29ca7045a1774792
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F01AtanH4 = N3.frac (809100809755059674423) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_b9d9b1dd02549a21
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-283992165351177409 : Int) * (809100809755059674423 : Int) * (((99 * 2 ^ 132 : Nat) : Int) : Int) = (-229778290949730442633166676899252710007 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F01AtanDown ^ 2)) * q11EdgeS003G010082F01AtanH4) = N3.frac (-229778290949730442633166676899252710007) (((99 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 132 : Nat) : Int) + (-229778290949730442633166676899252710007 : Int) * 7) * (((693 * 2 ^ 132 : Nat) : Int) : Int) = (537398821166118413027553211433626077976255 : Int) * 7 * ((99 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082F01AtanDown ^ 2)) * q11EdgeS003G010082F01AtanH4)) = N3.frac (537398821166118413027553211433626077976255) (((693 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (537398821166118413027553211433626077976255 : Int) * ((693 * 2 ^ 132 : Nat) : Int) = (537398821166118413027553211433626077976255 : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082F01AtanDown ^ 2)) * q11EdgeS003G010082F01AtanH4)) = q11EdgeS003G010082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F01AtanDown ^ 2) 3 2 q11EdgeS003G010082F01AtanH4 q11EdgeS003G010082F01AtanH3 q11EdgeS003G010082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5c5d3997791d8683 : q11EdgeS003G010082F01AtanH2 = N3.frac (39662704413352769235107254025413812836648934483566545391978131) (((495 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS003G010082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F01AtanH2_exact : hsum (-q11EdgeS003G010082F01AtanDown ^ 2) 2 4 = q11EdgeS003G010082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G010082F01AtanDown = N3.frac (532909153) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (532909153 : Int) * (532909153 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (283992165351177409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F01AtanDown ^ 2) = (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) := pow_two q11EdgeS003G010082F01AtanDown
  have hBridge8 : (q11EdgeS003G010082F01AtanDown ^ 2) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F01AtanDown ^ 2)) = N3.frac (-283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F01AtanH2 = N3.frac (39662704413352769235107254025413812836648934483566545391978131) (((495 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_5c5d3997791d8683
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F01AtanH3 = N3.frac (537398821166118413027553211433626077976255) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_29ca7045a1774792
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-283992165351177409 : Int) * (537398821166118413027553211433626077976255 : Int) * (((99 * 2 ^ 198 : Nat) : Int) : Int) = (-21802436411448016911261552005992315155117922511515456346185 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F01AtanDown ^ 2)) * q11EdgeS003G010082F01AtanH3) = N3.frac (-21802436411448016911261552005992315155117922511515456346185) (((99 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 198 : Nat) : Int) + (-21802436411448016911261552005992315155117922511515456346185 : Int) * 5) * (((495 * 2 ^ 198 : Nat) : Int) : Int) = (39662704413352769235107254025413812836648934483566545391978131 : Int) * 5 * ((99 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082F01AtanDown ^ 2)) * q11EdgeS003G010082F01AtanH3)) = N3.frac (39662704413352769235107254025413812836648934483566545391978131) (((495 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (39662704413352769235107254025413812836648934483566545391978131 : Int) * ((495 * 2 ^ 198 : Nat) : Int) = (39662704413352769235107254025413812836648934483566545391978131 : Int) * ((495 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082F01AtanDown ^ 2)) * q11EdgeS003G010082F01AtanH3)) = q11EdgeS003G010082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F01AtanDown ^ 2) 2 3 q11EdgeS003G010082F01AtanH3 q11EdgeS003G010082F01AtanH2 q11EdgeS003G010082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_10baaffcd6d67cb6 : q11EdgeS003G010082F01AtanH1 = N3.frac (4879793952074204341078000813186135116687989787082940891824700052949071211561654061) (((495 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS003G010082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F01AtanH1_exact : hsum (-q11EdgeS003G010082F01AtanDown ^ 2) 1 5 = q11EdgeS003G010082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G010082F01AtanDown = N3.frac (532909153) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (532909153 : Int) * (532909153 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (283992165351177409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F01AtanDown ^ 2) = (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) := pow_two q11EdgeS003G010082F01AtanDown
  have hBridge8 : (q11EdgeS003G010082F01AtanDown ^ 2) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F01AtanDown ^ 2)) = N3.frac (-283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F01AtanH1 = N3.frac (4879793952074204341078000813186135116687989787082940891824700052949071211561654061) (((495 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_10baaffcd6d67cb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F01AtanH2 = N3.frac (39662704413352769235107254025413812836648934483566545391978131) (((495 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_5c5d3997791d8683
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-283992165351177409 : Int) * (39662704413352769235107254025413812836648934483566545391978131 : Int) * (((495 * 2 ^ 264 : Nat) : Int) : Int) = (-11263897310031753613637593580842111034134365193716533201988295545179384429242579 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((495 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F01AtanDown ^ 2)) * q11EdgeS003G010082F01AtanH2) = N3.frac (-11263897310031753613637593580842111034134365193716533201988295545179384429242579) (((495 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 264 : Nat) : Int) + (-11263897310031753613637593580842111034134365193716533201988295545179384429242579 : Int) * 3) * (((495 * 2 ^ 264 : Nat) : Int) : Int) = (4879793952074204341078000813186135116687989787082940891824700052949071211561654061 : Int) * 3 * ((495 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082F01AtanDown ^ 2)) * q11EdgeS003G010082F01AtanH2)) = N3.frac (4879793952074204341078000813186135116687989787082940891824700052949071211561654061) (((495 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (4879793952074204341078000813186135116687989787082940891824700052949071211561654061 : Int) * ((495 * 2 ^ 264 : Nat) : Int) = (4879793952074204341078000813186135116687989787082940891824700052949071211561654061 : Int) * ((495 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082F01AtanDown ^ 2)) * q11EdgeS003G010082F01AtanH2)) = q11EdgeS003G010082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F01AtanDown ^ 2) 1 4 q11EdgeS003G010082F01AtanH2 q11EdgeS003G010082F01AtanH1 q11EdgeS003G010082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_df5ae425d26ca97b : q11EdgeS003G010082F01AtanH0 = N3.frac (1081303285516673769636370173282177760197573518478006181697473873953922965788783697190841878044515334931) (((495 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS003G010082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F01AtanH0_exact : hsum (-q11EdgeS003G010082F01AtanDown ^ 2) 0 6 = q11EdgeS003G010082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G010082F01AtanDown = N3.frac (532909153) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (532909153 : Int) * (532909153 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (283992165351177409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F01AtanDown ^ 2) = (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) := pow_two q11EdgeS003G010082F01AtanDown
  have hBridge8 : (q11EdgeS003G010082F01AtanDown ^ 2) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F01AtanDown ^ 2)) = N3.frac (-283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F01AtanH0 = N3.frac (1081303285516673769636370173282177760197573518478006181697473873953922965788783697190841878044515334931) (((495 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_df5ae425d26ca97b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F01AtanH1 = N3.frac (4879793952074204341078000813186135116687989787082940891824700052949071211561654061) (((495 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_10baaffcd6d67cb6
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-283992165351177409 : Int) * (4879793952074204341078000813186135116687989787082940891824700052949071211561654061 : Int) * (((495 * 2 ^ 330 : Nat) : Int) : Int) = (-1385823250917132928018429141044815652245349814133974333282576219003768814907384804797144581896307949 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((495 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F01AtanDown ^ 2)) * q11EdgeS003G010082F01AtanH1) = N3.frac (-1385823250917132928018429141044815652245349814133974333282576219003768814907384804797144581896307949) (((495 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 330 : Nat) : Int) + (-1385823250917132928018429141044815652245349814133974333282576219003768814907384804797144581896307949 : Int) * 1) * (((495 * 2 ^ 330 : Nat) : Int) : Int) = (1081303285516673769636370173282177760197573518478006181697473873953922965788783697190841878044515334931 : Int) * 1 * ((495 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082F01AtanDown ^ 2)) * q11EdgeS003G010082F01AtanH1)) = N3.frac (1081303285516673769636370173282177760197573518478006181697473873953922965788783697190841878044515334931) (((495 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1081303285516673769636370173282177760197573518478006181697473873953922965788783697190841878044515334931 : Int) * ((495 * 2 ^ 330 : Nat) : Int) = (1081303285516673769636370173282177760197573518478006181697473873953922965788783697190841878044515334931 : Int) * ((495 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082F01AtanDown ^ 2)) * q11EdgeS003G010082F01AtanH1)) = q11EdgeS003G010082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F01AtanDown ^ 2) 0 5 q11EdgeS003G010082F01AtanH1 q11EdgeS003G010082F01AtanH0 q11EdgeS003G010082F01AtanH1_exact hBridge33
theorem q11EdgeS003G010082F01AtanP0_exact : (q11EdgeS003G010082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G010082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G010082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_99b16d277226a5df : q11EdgeS003G010082F01AtanP1 = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS003G010082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F01AtanP1_exact : (q11EdgeS003G010082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G010082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G010082F01AtanP1 = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_99b16d277226a5df
  have hBridge2 : q11EdgeS003G010082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082F01AtanDown = N3.frac (532909153) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (532909153 : Int) * (532909153 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (283992165351177409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F01AtanDown ^ 2) = (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) := pow_two q11EdgeS003G010082F01AtanDown
  have hBridge10 : (q11EdgeS003G010082F01AtanDown ^ 2) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (283992165351177409 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (283992165351177409 : Int) * 1 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F01AtanP0 * (q11EdgeS003G010082F01AtanDown ^ 2)) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (283992165351177409 : Int) * ((1 * 2 ^ 66 : Nat) : Int) = (283992165351177409 : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F01AtanP0 * (q11EdgeS003G010082F01AtanDown ^ 2)) = q11EdgeS003G010082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F01AtanDown ^ 2) 0 q11EdgeS003G010082F01AtanP0 q11EdgeS003G010082F01AtanP1 q11EdgeS003G010082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9b21e586c313810d : q11EdgeS003G010082F01AtanP2 = N3.frac (80651549980850490485326542591953281) (((1 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS003G010082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F01AtanP2_exact : (q11EdgeS003G010082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G010082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G010082F01AtanP2 = N3.frac (80651549980850490485326542591953281) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_9b21e586c313810d
  have hBridge2 : q11EdgeS003G010082F01AtanP1 = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_99b16d277226a5df
  have hBridge3 : q11EdgeS003G010082F01AtanDown = N3.frac (532909153) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (532909153 : Int) * (532909153 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (283992165351177409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F01AtanDown ^ 2) = (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) := pow_two q11EdgeS003G010082F01AtanDown
  have hBridge10 : (q11EdgeS003G010082F01AtanDown ^ 2) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (283992165351177409 : Int) * (283992165351177409 : Int) * (((1 * 2 ^ 132 : Nat) : Int) : Int) = (80651549980850490485326542591953281 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F01AtanP1 * (q11EdgeS003G010082F01AtanDown ^ 2)) = N3.frac (80651549980850490485326542591953281) (((1 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80651549980850490485326542591953281 : Int) * ((1 * 2 ^ 132 : Nat) : Int) = (80651549980850490485326542591953281 : Int) * ((1 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F01AtanP1 * (q11EdgeS003G010082F01AtanDown ^ 2)) = q11EdgeS003G010082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F01AtanDown ^ 2) 1 q11EdgeS003G010082F01AtanP1 q11EdgeS003G010082F01AtanP2 q11EdgeS003G010082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_37b62622451a33a2 : q11EdgeS003G010082F01AtanP3 = N3.frac (22904408317990441688348860427669651596413662470628929) (((1 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS003G010082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F01AtanP3_exact : (q11EdgeS003G010082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G010082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G010082F01AtanP3 = N3.frac (22904408317990441688348860427669651596413662470628929) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_37b62622451a33a2
  have hBridge2 : q11EdgeS003G010082F01AtanP2 = N3.frac (80651549980850490485326542591953281) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_9b21e586c313810d
  have hBridge3 : q11EdgeS003G010082F01AtanDown = N3.frac (532909153) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (532909153 : Int) * (532909153 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (283992165351177409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F01AtanDown ^ 2) = (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) := pow_two q11EdgeS003G010082F01AtanDown
  have hBridge10 : (q11EdgeS003G010082F01AtanDown ^ 2) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80651549980850490485326542591953281 : Int) * (283992165351177409 : Int) * (((1 * 2 ^ 198 : Nat) : Int) : Int) = (22904408317990441688348860427669651596413662470628929 : Int) * ((1 * 2 ^ 132 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F01AtanP2 * (q11EdgeS003G010082F01AtanDown ^ 2)) = N3.frac (22904408317990441688348860427669651596413662470628929) (((1 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22904408317990441688348860427669651596413662470628929 : Int) * ((1 * 2 ^ 198 : Nat) : Int) = (22904408317990441688348860427669651596413662470628929 : Int) * ((1 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F01AtanP2 * (q11EdgeS003G010082F01AtanDown ^ 2)) = q11EdgeS003G010082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F01AtanDown ^ 2) 2 q11EdgeS003G010082F01AtanP2 q11EdgeS003G010082F01AtanP3 q11EdgeS003G010082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a4171b789909ffe7 : q11EdgeS003G010082F01AtanP4 = N3.frac (6504672514313624752170379547016668554752882396174422136977290886664961) (((1 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS003G010082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F01AtanP4_exact : (q11EdgeS003G010082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G010082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G010082F01AtanP4 = N3.frac (6504672514313624752170379547016668554752882396174422136977290886664961) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_a4171b789909ffe7
  have hBridge2 : q11EdgeS003G010082F01AtanP3 = N3.frac (22904408317990441688348860427669651596413662470628929) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_37b62622451a33a2
  have hBridge3 : q11EdgeS003G010082F01AtanDown = N3.frac (532909153) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (532909153 : Int) * (532909153 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (283992165351177409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F01AtanDown ^ 2) = (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) := pow_two q11EdgeS003G010082F01AtanDown
  have hBridge10 : (q11EdgeS003G010082F01AtanDown ^ 2) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22904408317990441688348860427669651596413662470628929 : Int) * (283992165351177409 : Int) * (((1 * 2 ^ 264 : Nat) : Int) : Int) = (6504672514313624752170379547016668554752882396174422136977290886664961 : Int) * ((1 * 2 ^ 198 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F01AtanP3 * (q11EdgeS003G010082F01AtanDown ^ 2)) = N3.frac (6504672514313624752170379547016668554752882396174422136977290886664961) (((1 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6504672514313624752170379547016668554752882396174422136977290886664961 : Int) * ((1 * 2 ^ 264 : Nat) : Int) = (6504672514313624752170379547016668554752882396174422136977290886664961 : Int) * ((1 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F01AtanP3 * (q11EdgeS003G010082F01AtanDown ^ 2)) = q11EdgeS003G010082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F01AtanDown ^ 2) 3 q11EdgeS003G010082F01AtanP3 q11EdgeS003G010082F01AtanP4 q11EdgeS003G010082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8bdebae2a401449d : q11EdgeS003G010082F01AtanP5 = N3.frac (1847276032240213822336628690294444009819599454549853735474352472874680009448878655066049) (((1 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS003G010082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F01AtanP5_exact : (q11EdgeS003G010082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G010082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G010082F01AtanP5 = N3.frac (1847276032240213822336628690294444009819599454549853735474352472874680009448878655066049) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_8bdebae2a401449d
  have hBridge2 : q11EdgeS003G010082F01AtanP4 = N3.frac (6504672514313624752170379547016668554752882396174422136977290886664961) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_a4171b789909ffe7
  have hBridge3 : q11EdgeS003G010082F01AtanDown = N3.frac (532909153) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (532909153 : Int) * (532909153 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (283992165351177409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F01AtanDown ^ 2) = (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) := pow_two q11EdgeS003G010082F01AtanDown
  have hBridge10 : (q11EdgeS003G010082F01AtanDown ^ 2) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6504672514313624752170379547016668554752882396174422136977290886664961 : Int) * (283992165351177409 : Int) * (((1 * 2 ^ 330 : Nat) : Int) : Int) = (1847276032240213822336628690294444009819599454549853735474352472874680009448878655066049 : Int) * ((1 * 2 ^ 264 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F01AtanP4 * (q11EdgeS003G010082F01AtanDown ^ 2)) = N3.frac (1847276032240213822336628690294444009819599454549853735474352472874680009448878655066049) (((1 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1847276032240213822336628690294444009819599454549853735474352472874680009448878655066049 : Int) * ((1 * 2 ^ 330 : Nat) : Int) = (1847276032240213822336628690294444009819599454549853735474352472874680009448878655066049 : Int) * ((1 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F01AtanP4 * (q11EdgeS003G010082F01AtanDown ^ 2)) = q11EdgeS003G010082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F01AtanDown ^ 2) 4 q11EdgeS003G010082F01AtanP4 q11EdgeS003G010082F01AtanP5 q11EdgeS003G010082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_91fa0dfe3ac5c222 : q11EdgeS003G010082F01AtanP6 = N3.frac (524611920397229734178223296291997231072615602994449556637329556897638636942480413496848197547584811687041) (((1 * 2 ^ 396 : Nat) : Int)) := by simp only [q11EdgeS003G010082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F01AtanP6_exact : (q11EdgeS003G010082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G010082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G010082F01AtanP6 = N3.frac (524611920397229734178223296291997231072615602994449556637329556897638636942480413496848197547584811687041) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_91fa0dfe3ac5c222
  have hBridge2 : q11EdgeS003G010082F01AtanP5 = N3.frac (1847276032240213822336628690294444009819599454549853735474352472874680009448878655066049) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_8bdebae2a401449d
  have hBridge3 : q11EdgeS003G010082F01AtanDown = N3.frac (532909153) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (532909153 : Int) * (532909153 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (283992165351177409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F01AtanDown ^ 2) = (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanDown) := pow_two q11EdgeS003G010082F01AtanDown
  have hBridge10 : (q11EdgeS003G010082F01AtanDown ^ 2) = N3.frac (283992165351177409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1847276032240213822336628690294444009819599454549853735474352472874680009448878655066049 : Int) * (283992165351177409 : Int) * (((1 * 2 ^ 396 : Nat) : Int) : Int) = (524611920397229734178223296291997231072615602994449556637329556897638636942480413496848197547584811687041 : Int) * ((1 * 2 ^ 330 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F01AtanP5 * (q11EdgeS003G010082F01AtanDown ^ 2)) = N3.frac (524611920397229734178223296291997231072615602994449556637329556897638636942480413496848197547584811687041) (((1 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (524611920397229734178223296291997231072615602994449556637329556897638636942480413496848197547584811687041 : Int) * ((1 * 2 ^ 396 : Nat) : Int) = (524611920397229734178223296291997231072615602994449556637329556897638636942480413496848197547584811687041 : Int) * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F01AtanP5 * (q11EdgeS003G010082F01AtanDown ^ 2)) = q11EdgeS003G010082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F01AtanDown ^ 2) 5 q11EdgeS003G010082F01AtanP5 q11EdgeS003G010082F01AtanP6 q11EdgeS003G010082F01AtanP5_exact hBridge19
def q11EdgeS003G010082F01AtanSeries : QI := ⟨((552743657917409568299674682236730064757440040368020357001852454255663592071176482979451061680265781150452010881518513188641268557041 : Rat) / (6435 * 2 ^ 429)), ((552743657925523506190425444461332540153668206440684615272760560526340664185552886710692343250197613795847626123771613911870430518031 : Rat) / (6435 * 2 ^ 429))⟩
def q11EdgeS003G010082F01AtanShifted : QI := ⟨((552743657917409568299674682236730064757440040368020357001852454255663592071176482979451061680265781150452010881518513188641268557041 : Rat) / (6435 * 2 ^ 429)), ((552743657925523506190425444461332540153668206440684615272760560526340664185552886710692343250197613795847626123771613911870430518031 : Rat) / (6435 * 2 ^ 429))⟩
def q11EdgeS003G010082F01AtanPositive : QI := ⟨((256737367021094381206011739641140565563919126049888747843951853909367697714684155364251885581294240356520007391322071462424294629535934287207075437 : Rat) / (122737884521484375 * 2 ^ 429)), ((256737367021249142290289008736156493535753230669106927877634520453724721359463961386597981655575071404647204723712922410488544489676383428934496659 : Rat) / (122737884521484375 * 2 ^ 429))⟩
def q11EdgeS003G010082F01AtanValue : QI := ⟨((414745941311 : Rat) / 274877906944), ((829491882623 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a7793c7936c222eb : q11EdgeS003G010082F01AtanSeries.lo = N3.frac (552743657917409568299674682236730064757440040368020357001852454255663592071176482979451061680265781150452010881518513188641268557041) (((6435 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G010082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e1a349c1ee80729 : q11EdgeS003G010082F01AtanSeries.hi = N3.frac (552743657925523506190425444461332540153668206440684615272760560526340664185552886710692343250197613795847626123771613911870430518031) (((6435 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G010082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F01AtanSeries_exact : atser q11EdgeS003G010082F01AtanRatio = q11EdgeS003G010082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G010082F01AtanRatio q11EdgeS003G010082F01AtanDown q11EdgeS003G010082F01AtanUp q11EdgeS003G010082F01AtanH0 q11EdgeS003G010082F01AtanP6 q11EdgeS003G010082F01AtanSeries
    q11EdgeS003G010082F01AtanDown_exact q11EdgeS003G010082F01AtanUp_exact q11EdgeS003G010082F01AtanH0_exact q11EdgeS003G010082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F01AtanDown = N3.frac (532909153) (8589934592) := rfl
  have hBridge5 : q11EdgeS003G010082F01AtanUp = N3.frac (68212371585) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G010082F01AtanH0 = N3.frac (1081303285516673769636370173282177760197573518478006181697473873953922965788783697190841878044515334931) (((495 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_df5ae425d26ca97b
  have hBridge7 : q11EdgeS003G010082F01AtanP6 = N3.frac (524611920397229734178223296291997231072615602994449556637329556897638636942480413496848197547584811687041) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_91fa0dfe3ac5c222
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt10 : (0 : Int) * 8589934592 ≤ (532909153 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 532909153 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G010082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (532909153 : Int) * (1081303285516673769636370173282177760197573518478006181697473873953922965788783697190841878044515334931 : Int) * (((495 * 2 ^ 363 : Nat) : Int) : Int) = (576236418020807785954235147038268580182326016387344123417164904408413848725748696970180024585631963433590523443 : Int) * 8589934592 * ((495 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanH0) = N3.frac (576236418020807785954235147038268580182326016387344123417164904408413848725748696970180024585631963433590523443) (((495 * 2 ^ 363 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (532909153 : Int) * (524611920397229734178223296291997231072615602994449556637329556897638636942480413496848197547584811687041 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (279570494152591121187332127871836285089252862486356376928824822348185913713091746875695141124660099191805520386273 : Int) * 8589934592 * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanP6) = N3.frac (279570494152591121187332127871836285089252862486356376928824822348185913713091746875695141124660099191805520386273) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (279570494152591121187332127871836285089252862486356376928824822348185913713091746875695141124660099191805520386273 : Int) * 1 * (((13 * 2 ^ 429 : Nat) : Int) : Int) = (279570494152591121187332127871836285089252862486356376928824822348185913713091746875695141124660099191805520386273 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanP6) / (13 : Rat)) = N3.frac (279570494152591121187332127871836285089252862486356376928824822348185913713091746875695141124660099191805520386273) (((13 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((576236418020807785954235147038268580182326016387344123417164904408413848725748696970180024585631963433590523443 : Int) * ((13 * 2 ^ 429 : Nat) : Int) - (279570494152591121187332127871836285089252862486356376928824822348185913713091746875695141124660099191805520386273 : Int) * ((495 * 2 ^ 363 : Nat) : Int)) * (((6435 * 2 ^ 429 : Nat) : Int) : Int) = (552743657917409568299674682236730064757440040368020357001852454255663592071176482979451061680265781150452010881518513188641268557041 : Int) * ((495 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanH0) - ((q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanP6) / (13 : Rat))) = N3.frac (552743657917409568299674682236730064757440040368020357001852454255663592071176482979451061680265781150452010881518513188641268557041) (((6435 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((576236418020807785954235147038268580182326016387344123417164904408413848725748696970180024585631963433590523443 : Int) * ((13 * 2 ^ 429 : Nat) : Int) + (279570494152591121187332127871836285089252862486356376928824822348185913713091746875695141124660099191805520386273 : Int) * ((495 * 2 ^ 363 : Nat) : Int)) * (((6435 * 2 ^ 429 : Nat) : Int) : Int) = (552743657917409845074463893301940040216246633485942595362186315748476751607750607683505637641095188088641724295016713076106450967311 : Int) * ((495 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanH0) + ((q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanP6) / (13 : Rat))) = N3.frac (552743657917409845074463893301940040216246633485942595362186315748476751607750607683505637641095188088641724295016713076106450967311) (((6435 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((68212371585 : Int) * 8589934592 - (532909153 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge43 : (q11EdgeS003G010082F01AtanUp - q11EdgeS003G010082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((552743657917409845074463893301940040216246633485942595362186315748476751607750607683505637641095188088641724295016713076106450967311 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 429 : Nat) : Int) : Int) = (552743657925523506190425444461332540153668206440684615272760560526340664185552886710692343250197613795847626123771613911870430518031 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanH0) + ((q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G010082F01AtanUp - q11EdgeS003G010082F01AtanDown)) = N3.frac (552743657925523506190425444461332540153668206440684615272760560526340664185552886710692343250197613795847626123771613911870430518031) (((6435 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G010082F01AtanSeries.lo = N3.frac (552743657917409568299674682236730064757440040368020357001852454255663592071176482979451061680265781150452010881518513188641268557041) (((6435 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_a7793c7936c222eb
  have hBridge52 : q11EdgeS003G010082F01AtanSeries.hi = N3.frac (552743657925523506190425444461332540153668206440684615272760560526340664185552886710692343250197613795847626123771613911870430518031) (((6435 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_0e1a349c1ee80729
  have hInt53 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (552743657917409568299674682236730064757440040368020357001852454255663592071176482979451061680265781150452010881518513188641268557041 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) = (552743657917409568299674682236730064757440040368020357001852454255663592071176482979451061680265781150452010881518513188641268557041 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanH0) - ((q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanP6) / (13 : Rat))) = q11EdgeS003G010082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (552743657925523506190425444461332540153668206440684615272760560526340664185552886710692343250197613795847626123771613911870430518031 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) = (552743657925523506190425444461332540153668206440684615272760560526340664185552886710692343250197613795847626123771613911870430518031 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanH0) + ((q11EdgeS003G010082F01AtanDown * q11EdgeS003G010082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G010082F01AtanUp - q11EdgeS003G010082F01AtanDown)) = q11EdgeS003G010082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8250e3b8358621f5 : q11EdgeS003G010082F01AtanShifted.lo = N3.frac (552743657917409568299674682236730064757440040368020357001852454255663592071176482979451061680265781150452010881518513188641268557041) (((6435 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G010082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_612b0e6fbab8da8a : q11EdgeS003G010082F01AtanShifted.hi = N3.frac (552743657925523506190425444461332540153668206440684615272760560526340664185552886710692343250197613795847626123771613911870430518031) (((6435 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G010082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F01AtanShifted_exact : atanS q11EdgeS003G010082F01AtanReduced = q11EdgeS003G010082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G010082F01AtanReduced q11EdgeS003G010082F01AtanRatio q11EdgeS003G010082F01AtanIndex q11EdgeS003G010082F01AtanSeries q11EdgeS003G010082F01AtanShifted
    q11EdgeS003G010082F01AtanIndex_exact q11EdgeS003G010082F01AtanRatio_exact q11EdgeS003G010082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F01AtanSeries.lo = N3.frac (552743657917409568299674682236730064757440040368020357001852454255663592071176482979451061680265781150452010881518513188641268557041) (((6435 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_a7793c7936c222eb
  have hBridge5 : q11EdgeS003G010082F01AtanSeries.hi = N3.frac (552743657925523506190425444461332540153668206440684615272760560526340664185552886710692343250197613795847626123771613911870430518031) (((6435 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_0e1a349c1ee80729
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) + (552743657917409568299674682236730064757440040368020357001852454255663592071176482979451061680265781150452010881518513188641268557041 : Int) * 1) * (((6435 * 2 ^ 429 : Nat) : Int) : Int) = (552743657917409568299674682236730064757440040368020357001852454255663592071176482979451061680265781150452010881518513188641268557041 : Int) * 1 * ((6435 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G010082F01AtanSeries.lo) = N3.frac (552743657917409568299674682236730064757440040368020357001852454255663592071176482979451061680265781150452010881518513188641268557041) (((6435 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) + (552743657925523506190425444461332540153668206440684615272760560526340664185552886710692343250197613795847626123771613911870430518031 : Int) * 1) * (((6435 * 2 ^ 429 : Nat) : Int) : Int) = (552743657925523506190425444461332540153668206440684615272760560526340664185552886710692343250197613795847626123771613911870430518031 : Int) * 1 * ((6435 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G010082F01AtanSeries.hi) = N3.frac (552743657925523506190425444461332540153668206440684615272760560526340664185552886710692343250197613795847626123771613911870430518031) (((6435 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G010082F01AtanShifted.lo = N3.frac (552743657917409568299674682236730064757440040368020357001852454255663592071176482979451061680265781150452010881518513188641268557041) (((6435 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_8250e3b8358621f5
  have hBridge17 : q11EdgeS003G010082F01AtanShifted.hi = N3.frac (552743657925523506190425444461332540153668206440684615272760560526340664185552886710692343250197613795847626123771613911870430518031) (((6435 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_612b0e6fbab8da8a
  have hInt18 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (552743657917409568299674682236730064757440040368020357001852454255663592071176482979451061680265781150452010881518513188641268557041 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) = (552743657917409568299674682236730064757440040368020357001852454255663592071176482979451061680265781150452010881518513188641268557041 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G010082F01AtanSeries.lo) = q11EdgeS003G010082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (552743657925523506190425444461332540153668206440684615272760560526340664185552886710692343250197613795847626123771613911870430518031 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) = (552743657925523506190425444461332540153668206440684615272760560526340664185552886710692343250197613795847626123771613911870430518031 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G010082F01AtanSeries.hi) = q11EdgeS003G010082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G010082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2fd72e6368e99472 : q11EdgeS003G010082F01AtanPositive.lo = N3.frac (256737367021094381206011739641140565563919126049888747843951853909367697714684155364251885581294240356520007391322071462424294629535934287207075437) (((122737884521484375 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G010082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef4002bbe2b1066d : q11EdgeS003G010082F01AtanPositive.hi = N3.frac (256737367021249142290289008736156493535753230669106927877634520453724721359463961386597981655575071404647204723712922410488544489676383428934496659) (((122737884521484375 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G010082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F01AtanPositive_exact : atanP q11EdgeS003G010082F01AtanMagnitude = q11EdgeS003G010082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G010082F01AtanMagnitude q11EdgeS003G010082F01AtanReduced q11EdgeS003G010082F01AtanShifted q11EdgeS003G010082F01AtanPositive
    q11EdgeS003G010082F01AtanReduced_exact q11EdgeS003G010082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F01AtanMagnitude = N3.frac (1225511125167093612709) (76029228012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt7 : (1 : Int) * 76029228012500000000 < (1225511125167093612709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1149481897154593612708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G010082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G010082F01AtanShifted.lo = N3.frac (552743657917409568299674682236730064757440040368020357001852454255663592071176482979451061680265781150452010881518513188641268557041) (((6435 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_8250e3b8358621f5
  have hBridge24 : q11EdgeS003G010082F01AtanShifted.hi = N3.frac (552743657925523506190425444461332540153668206440684615272760560526340664185552886710692343250197613795847626123771613911870430518031) (((6435 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_612b0e6fbab8da8a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) - (552743657925523506190425444461332540153668206440684615272760560526340664185552886710692343250197613795847626123771613911870430518031 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 429 : Nat) : Int) : Int) = (256737367021094381206011739641140565563919126049888747843951853909367697714684155364251885581294240356520007391322071462424294629535934287207075437 : Int) * 100000000000000000000 * ((6435 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082F01AtanShifted.hi) = N3.frac (256737367021094381206011739641140565563919126049888747843951853909367697714684155364251885581294240356520007391322071462424294629535934287207075437) (((122737884521484375 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) - (552743657917409568299674682236730064757440040368020357001852454255663592071176482979451061680265781150452010881518513188641268557041 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 429 : Nat) : Int) : Int) = (256737367021249142290289008736156493535753230669106927877634520453724721359463961386597981655575071404647204723712922410488544489676383428934496659 : Int) * 200000000000000000000 * ((6435 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082F01AtanShifted.lo) = N3.frac (256737367021249142290289008736156493535753230669106927877634520453724721359463961386597981655575071404647204723712922410488544489676383428934496659) (((122737884521484375 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G010082F01AtanPositive.lo = N3.frac (256737367021094381206011739641140565563919126049888747843951853909367697714684155364251885581294240356520007391322071462424294629535934287207075437) (((122737884521484375 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_2fd72e6368e99472
  have hBridge46 : q11EdgeS003G010082F01AtanPositive.hi = N3.frac (256737367021249142290289008736156493535753230669106927877634520453724721359463961386597981655575071404647204723712922410488544489676383428934496659) (((122737884521484375 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_ef4002bbe2b1066d
  have hInt47 : (((122737884521484375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (256737367021094381206011739641140565563919126049888747843951853909367697714684155364251885581294240356520007391322071462424294629535934287207075437 : Int) * ((122737884521484375 * 2 ^ 429 : Nat) : Int) = (256737367021094381206011739641140565563919126049888747843951853909367697714684155364251885581294240356520007391322071462424294629535934287207075437 : Int) * ((122737884521484375 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082F01AtanShifted.hi) = q11EdgeS003G010082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (256737367021249142290289008736156493535753230669106927877634520453724721359463961386597981655575071404647204723712922410488544489676383428934496659 : Int) * ((122737884521484375 * 2 ^ 429 : Nat) : Int) = (256737367021249142290289008736156493535753230669106927877634520453724721359463961386597981655575071404647204723712922410488544489676383428934496659 : Int) * ((122737884521484375 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082F01AtanShifted.lo) = q11EdgeS003G010082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G010082F01AtanValue_exact : atanI q11EdgeS003G010082F01AtanArgument = q11EdgeS003G010082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G010082F01AtanArgument q11EdgeS003G010082F01AtanMagnitude q11EdgeS003G010082F01AtanPositive q11EdgeS003G010082F01AtanValue
    q11EdgeS003G010082F01AtanMagnitude_exact q11EdgeS003G010082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F01AtanArgument = N3.frac (1225511125167093612709) (76029228012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt7 : (0 : Int) * 76029228012500000000 ≤ (1225511125167093612709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1225511125167093612709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G010082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082F01AtanPositive.lo = N3.frac (256737367021094381206011739641140565563919126049888747843951853909367697714684155364251885581294240356520007391322071462424294629535934287207075437) (((122737884521484375 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_2fd72e6368e99472
  have hBridge10 : q11EdgeS003G010082F01AtanPositive.hi = N3.frac (256737367021249142290289008736156493535753230669106927877634520453724721359463961386597981655575071404647204723712922410488544489676383428934496659) (((122737884521484375 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_ef4002bbe2b1066d
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1658983765244 : Int) * ((122737884521484375 * 2 ^ 429 : Nat) : Int) ≤ (256737367021094381206011739641140565563919126049888747843951853909367697714684155364251885581294240356520007391322071462424294629535934287207075437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 80196003274060536684321312376587129987906376430620749151751527090373688921898242965932870886709612187796004956081479427473362012021806520296538112 rfl
  have hInt13 : (256737367021094381206011739641140565563919126049888747843951853909367697714684155364251885581294240356520007391322071462424294629535934287207075437 : Int) * 1099511627776 < ((1658983765244 : Int)+1) * ((122737884521484375 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 89959803092549452685901687911048135663924988964385236692117072813258361742328297449470831880473102131973973019159533000042132387978193479703461887 rfl
  have hBridge14 : (rdn q11EdgeS003G010082F01AtanPositive.lo) = N3.frac (1658983765244) 1099511627776 := root129_rdn_cert (1658983765244 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1658983765246 : Int)-1) * ((122737884521484375 * 2 ^ 429 : Nat) : Int) < (256737367021249142290289008736156493535753230669106927877634520453724721359463961386597981655575071404647204723712922410488544489676383428934496659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 80201808597529410491039685047438514444136792362265963330090902157106562980955627621929122399901833101855482736756666955363443412480838816323600383 rfl
  have hInt17 : (256737367021249142290289008736156493535753230669106927877634520453724721359463961386597981655575071404647204723712922410488544489676383428934496659 : Int) * 1099511627776 ≤ (1658983765246 : Int) * ((122737884521484375 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 89953997769080578879183315240196751207694573032740022513777697746525487683270912793474580367280881217914495238484345472152050987519161183676399616 rfl
  have hBridge18 : (rup q11EdgeS003G010082F01AtanPositive.hi) = N3.frac (1658983765246) 1099511627776 := root129_rup_cert (1658983765246 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G010082F01AtanValue.lo = N3.frac (414745941311) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G010082F01AtanValue.hi = N3.frac (829491882623) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1658983765244 : Int) * 274877906944 = (414745941311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G010082F01AtanPositive.lo) = q11EdgeS003G010082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1658983765246 : Int) * 549755813888 = (829491882623 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G010082F01AtanPositive.hi) = q11EdgeS003G010082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G010082F01 : EV := ⟨⟨((961076266891 : Rat) / 549755813888), ((1922152533787 : Rat) / 1099511627776)⟩, ⟨((46633224097 : Rat) / 34359738368), ((1492263171105 : Rat) / 1099511627776)⟩, ⟨((414745941311 : Rat) / 274877906944), ((829491882623 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G010082F01AtU_exact : edge q11EdgeS003G010082F01U q11EdgeS003G010082Y = q11EdgeS003G010082F01 := by
  refine q11Edge082_exact q11EdgeS003G010082F01U q11EdgeS003G010082Y q11EdgeS003G010082F01LogArgument q11EdgeS003G010082F01AtanArgument q11EdgeS003G010082F01LogValue q11EdgeS003G010082F01AtanValue q11EdgeS003G010082F01
    q11EdgeS003G010082F01LogArgument_exact q11EdgeS003G010082F01AtanArgument_exact q11EdgeS003G010082F01LogValue_exact q11EdgeS003G010082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F01U = N3.frac (1225511125167093612709) (316027281943320205000) := rfl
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
  have hInt18 : (0 : Int) * 316027281943320205000 ≤ (1225511125167093612709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1225511125167093612709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G010082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63205456388664041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63205456388664040 rfl
  have hInt22 : (0 : Int) * 63205456388664041 ≤ (15205845602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15205845602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G010082F01LogValue.lo = N3.frac (46633224097) (17179869184) := rfl
  have hBridge25 : q11EdgeS003G010082F01LogValue.hi = N3.frac (1492263171105) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (46633224097 : Int) * (34359738368 : Int) = (46633224097 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F01LogValue.lo) = N3.frac (46633224097) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1492263171105 : Int) * (1099511627776 : Int) = (1492263171105 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F01LogValue.hi) = N3.frac (1492263171105) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G010082F01AtanValue.lo = N3.frac (414745941311) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G010082F01AtanValue.hi = N3.frac (829491882623) (549755813888) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((46633224097 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (12273485729 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F01LogValue.lo) - (1 : Rat)) = N3.frac (12273485729) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10858614724722652849048125440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1225511125167093612709 : Int) * (12273485729 : Int) * (10858614724722652849048125440000 : Int) = (15041293305469056195990964529861 : Int) * 316027281943320205000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS003G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F01LogValue.lo) - (1 : Rat))) = N3.frac (15041293305469056195990964529861) (10858614724722652849048125440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (542930736236132642452406272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15205845602500000 : Int) * (414745941311 : Int) * (542930736236132642452406272 : Int) = (197080085869956013589921875 : Int) * 63205456388664041 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G010082Y * q11EdgeS003G010082F01AtanValue.lo) = N3.frac (197080085869956013589921875) (542930736236132642452406272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10858614724722652849048125440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (542930736236132642452406272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (374434990507677684449935360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15041293305469056195990964529861 : Int) * 542930736236132642452406272 + (197080085869956013589921875 : Int) * 10858614724722652849048125440000) * (374434990507677684449935360000 : Int) = (654582586995454360958255242409 : Int) * 10858614724722652849048125440000 * 542930736236132642452406272 := rfl
  have hBridge57 : ((q11EdgeS003G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F01AtanValue.lo)) = N3.frac (654582586995454360958255242409) (374434990507677684449935360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1492263171105 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (392751543329 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F01LogValue.hi) - (1 : Rat)) = N3.frac (392751543329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (347475671191124891169540014080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1225511125167093612709 : Int) * (392751543329 : Int) * (347475671191124891169540014080000 : Int) = (481321385776235309396877958568261 : Int) * 316027281943320205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F01LogValue.hi) - (1 : Rat))) = N3.frac (481321385776235309396877958568261) (347475671191124891169540014080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1085861472472265284904812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15205845602500000 : Int) * (829491882623 : Int) * (1085861472472265284904812544 : Int) = (394160171740387209854921875 : Int) * 63205456388664041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G010082Y * q11EdgeS003G010082F01AtanValue.hi) = N3.frac (394160171740387209854921875) (1085861472472265284904812544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (347475671191124891169540014080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085861472472265284904812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (347475671191124891169540014080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((481321385776235309396877958568261 : Int) * 1085861472472265284904812544 + (394160171740387209854921875 : Int) * 347475671191124891169540014080000) * (347475671191124891169540014080000 : Int) = (607452640733159216550452958568261 : Int) * 347475671191124891169540014080000 * 1085861472472265284904812544 := rfl
  have hBridge77 : ((q11EdgeS003G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F01AtanValue.hi)) = N3.frac (607452640733159216550452958568261) (347475671191124891169540014080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (374434990507677684449935360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1922152533782 : Int) * 374434990507677684449935360000 ≤ (654582586995454360958255242409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225373839907171615888726032384 rfl
  have hInt80 : (654582586995454360958255242409 : Int) * 1099511627776 < ((1922152533782 : Int)+1) * 374434990507677684449935360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149061150600506068561209327615 rfl
  have hBridge81 : (rdn ((q11EdgeS003G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F01AtanValue.lo))) = N3.frac (1922152533782) 1099511627776 := root129_rdn_cert (1922152533782 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (347475671191124891169540014080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1922152533787 : Int)-1) * 347475671191124891169540014080000 < (607452640733159216550452958568261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333898011260577137517622812737535 rfl
  have hInt84 : (607452640733159216550452958568261 : Int) * 1099511627776 ≤ (1922152533787 : Int) * 347475671191124891169540014080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13577659930547753651917201342464 rfl
  have hBridge85 : (rup ((q11EdgeS003G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F01AtanValue.hi))) = N3.frac (1922152533787) 1099511627776 := root129_rup_cert (1922152533787 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G010082F01.g.lo = N3.frac (961076266891) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1922152533782 : Int) * 549755813888 = (961076266891 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F01AtanValue.lo))) = q11EdgeS003G010082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G010082F01.g.hi = N3.frac (1922152533787) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1922152533787 : Int) * 1099511627776 = (1922152533787 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F01AtanValue.hi))) = q11EdgeS003G010082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G010082F01.l.lo = N3.frac (46633224097) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (46633224097 : Int) * 34359738368 = (46633224097 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F01LogValue.lo) = q11EdgeS003G010082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G010082F01.l.hi = N3.frac (1492263171105) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1492263171105 : Int) * 1099511627776 = (1492263171105 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F01LogValue.hi) = q11EdgeS003G010082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G010082F01.a.lo = N3.frac (414745941311) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (414745941311 : Int) * 274877906944 = (414745941311 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G010082F01AtanValue.lo = q11EdgeS003G010082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G010082F01.a.hi = N3.frac (829491882623) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (829491882623 : Int) * 549755813888 = (829491882623 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G010082F01AtanValue.hi = q11EdgeS003G010082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G010082F01_exact : edge (q11EdgeS003G010082X + frequencyEdge 1) q11EdgeS003G010082Y = q11EdgeS003G010082F01 := by
  rw [q11EdgeS003G010082F01U_exact]
  exact q11EdgeS003G010082F01AtU_exact

end Li2Lean.P0.Q11Data
end
