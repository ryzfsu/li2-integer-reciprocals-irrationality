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
def q11EdgeS003G010082F03U : Rat := ((1857565689053734022709 : Rat) / 316027281943320205000)
def q11EdgeS003G010082F03LogArgument : Rat := ((3456330732661850389535414058198491327698681 : Rat) / 99873242932482800886878219161242025000000)
def q11EdgeS003G010082F03AtanArgument : Rat := ((1857565689053734022709 : Rat) / 76029228012500000000)
theorem q11EdgeS003G010082F03U_exact : q11EdgeS003G010082X + frequencyEdge 3 = q11EdgeS003G010082F03U := by
  have hBridge1 : q11EdgeS003G010082X = N3.frac (751470202252113305209) (316027281943320205000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751470202252113305209 : Int) * 2 + (7 : Int) * 316027281943320205000) * (316027281943320205000 : Int) = (1857565689053734022709 : Int) * 316027281943320205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G010082X + frequencyEdge 3) = N3.frac (1857565689053734022709) (316027281943320205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G010082F03U = N3.frac (1857565689053734022709) (316027281943320205000) := rfl
  have hInt9 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1857565689053734022709 : Int) * 316027281943320205000 = (1857565689053734022709 : Int) * 316027281943320205000 := rfl
  have hBridge12 : (q11EdgeS003G010082X + frequencyEdge 3) = q11EdgeS003G010082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G010082F03LogArgument_exact : q11EdgeS003G010082F03U ^ 2 + q11EdgeS003G010082Y ^ 2 = q11EdgeS003G010082F03LogArgument := by
  have hBridge1 : q11EdgeS003G010082F03U = N3.frac (1857565689053734022709) (316027281943320205000) := rfl
  have hInt2 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857565689053734022709 : Int) * (1857565689053734022709 : Int) * (99873242932482800886878219161242025000000 : Int) = (3450550289149673674835257808198491327698681 : Int) * 316027281943320205000 * 316027281943320205000 := rfl
  have hBridge6 : (q11EdgeS003G010082F03U * q11EdgeS003G010082F03U) = N3.frac (3450550289149673674835257808198491327698681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F03U ^ 2) = (q11EdgeS003G010082F03U * q11EdgeS003G010082F03U) := pow_two q11EdgeS003G010082F03U
  have hBridge8 : (q11EdgeS003G010082F03U ^ 2) = N3.frac (3450550289149673674835257808198491327698681) (99873242932482800886878219161242025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3450550289149673674835257808198491327698681 : Int) * 3994929717299312035475128766449681 + (231217740487068588006250000000000 : Int) * 99873242932482800886878219161242025000000) * (99873242932482800886878219161242025000000 : Int) = (3456330732661850389535414058198491327698681 : Int) * 99873242932482800886878219161242025000000 * 3994929717299312035475128766449681 := rfl
  have hBridge21 : ((q11EdgeS003G010082F03U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = N3.frac (3456330732661850389535414058198491327698681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G010082F03LogArgument = N3.frac (3456330732661850389535414058198491327698681) (99873242932482800886878219161242025000000) := rfl
  have hInt23 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3456330732661850389535414058198491327698681 : Int) * 99873242932482800886878219161242025000000 = (3456330732661850389535414058198491327698681 : Int) * 99873242932482800886878219161242025000000 := rfl
  have hBridge26 : ((q11EdgeS003G010082F03U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = q11EdgeS003G010082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G010082F03AtanArgument_exact : q11EdgeS003G010082F03U / q11EdgeS003G010082Y = q11EdgeS003G010082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G010082F03U = N3.frac (1857565689053734022709) (316027281943320205000) := rfl
  have hBridge2 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15205845602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1857565689053734022709 : Int) * 63205456388664041 * (76029228012500000000 : Int) = (1857565689053734022709 : Int) * 316027281943320205000 * (15205845602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G010082F03U / q11EdgeS003G010082Y) = N3.frac (1857565689053734022709) (76029228012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G010082F03AtanArgument = N3.frac (1857565689053734022709) (76029228012500000000) := rfl
  have hInt10 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1857565689053734022709 : Int) * 76029228012500000000 = (1857565689053734022709 : Int) * 76029228012500000000 := rfl
  have hBridge13 : (q11EdgeS003G010082F03U / q11EdgeS003G010082Y) = q11EdgeS003G010082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G010082F03LogK : Int := 5
def q11EdgeS003G010082F03LogDown : Rat := ((1189093456871 : Rat) / 1099511627776)
def q11EdgeS003G010082F03LogUp : Rat := ((148636682109 : Rat) / 137438953472)
def q11EdgeS003G010082F03LogY : Rat := ((89581829095 : Rat) / 2288605084647)
theorem q11EdgeS003G010082F03LogK_exact : logRed q11EdgeS003G010082F03LogArgument = q11EdgeS003G010082F03LogK := by
  have hBridge1 : q11EdgeS003G010082F03LogArgument = N3.frac (3456330732661850389535414058198491327698681) (99873242932482800886878219161242025000000) := rfl
  have hInt2 : (99873242932482800886878219161242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10914146882191280327560371779135685971721 : Int) * 3456330732661850389535414058198491327698681 + (-377707784208078731727494316177722719955207 : Int) * 99873242932482800886878219161242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G010082F03LogArgument.num = (3456330732661850389535414058198491327698681 : Int) ∧ q11EdgeS003G010082F03LogArgument.den = (99873242932482800886878219161242025000000 : Nat) := N3.canonical hInt2 (10914146882191280327560371779135685971721) (-377707784208078731727494316177722719955207) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3456330732661850389535414058198491327698681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3456330732661850389535414058198491327698681 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3456330732661850389535414058198491327698681 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99873242932482800886878219161242025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99873242932482800886878219161242025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99873242932482800886878219161242025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3195943773839449628380103013159744800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3456330732661850389535414058198491327698681 : Int) * 1 * (3195943773839449628380103013159744800000000 : Int) = (3456330732661850389535414058198491327698681 : Int) * 99873242932482800886878219161242025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G010082F03LogArgument / pow2z (5 : Int)) = N3.frac (3456330732661850389535414058198491327698681) (3195943773839449628380103013159744800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3195943773839449628380103013159744800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3195943773839449628380103013159744799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3456330732661850389535414058198491327698681 : Int) * 3 ≤ (4 : Int) * 3195943773839449628380103013159744800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2414782897372247344914169878043505216903957 rfl
  have hBridge42 : (q11EdgeS003G010082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3195943773839449628380103013159744800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3195943773839449628380103013159744799999999 rfl
  have hInt45 : (2 : Int) * 3195943773839449628380103013159744800000000 ≤ (3456330732661850389535414058198491327698681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3977104650306651911846036148275984383096043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G010082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G010082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G010082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3456330732661850389535414058198491327698681 : Int) - (Nat.log2 99873242932482800886878219161242025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G010082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G010082F03LogDown_exact : rdn (q11EdgeS003G010082F03LogArgument / pow2z q11EdgeS003G010082F03LogK) = q11EdgeS003G010082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G010082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G010082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F03LogArgument = N3.frac (3456330732661850389535414058198491327698681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3195943773839449628380103013159744800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3456330732661850389535414058198491327698681 : Int) * 1 * (3195943773839449628380103013159744800000000 : Int) = (3456330732661850389535414058198491327698681 : Int) * 99873242932482800886878219161242025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F03LogArgument / pow2z q11EdgeS003G010082F03LogK) = N3.frac (3456330732661850389535414058198491327698681) (3195943773839449628380103013159744800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3195943773839449628380103013159744800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1189093456871 : Int) * 3195943773839449628380103013159744800000000 ≤ (3456330732661850389535414058198491327698681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1145236411689787654773049053229661558163456 rfl
  have hInt18 : (3456330732661850389535414058198491327698681 : Int) * 1099511627776 < ((1189093456871 : Int)+1) * 3195943773839449628380103013159744800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2050707362149661973607053959930083241836543 rfl
  have hBridge19 : (rdn (q11EdgeS003G010082F03LogArgument / pow2z q11EdgeS003G010082F03LogK)) = N3.frac (1189093456871) 1099511627776 := root129_rdn_cert (1189093456871 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082F03LogDown = N3.frac (1189093456871) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1189093456871 : Int) * 1099511627776 = (1189093456871 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G010082F03LogArgument / pow2z q11EdgeS003G010082F03LogK)) = q11EdgeS003G010082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082F03LogUp_exact : rup (q11EdgeS003G010082F03LogArgument / pow2z q11EdgeS003G010082F03LogK) = q11EdgeS003G010082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G010082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G010082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F03LogArgument = N3.frac (3456330732661850389535414058198491327698681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3195943773839449628380103013159744800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3456330732661850389535414058198491327698681 : Int) * 1 * (3195943773839449628380103013159744800000000 : Int) = (3456330732661850389535414058198491327698681 : Int) * 99873242932482800886878219161242025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F03LogArgument / pow2z q11EdgeS003G010082F03LogK) = N3.frac (3456330732661850389535414058198491327698681) (3195943773839449628380103013159744800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3195943773839449628380103013159744800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1189093456872 : Int)-1) * 3195943773839449628380103013159744800000000 < (3456330732661850389535414058198491327698681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145236411689787654773049053229661558163455 rfl
  have hInt18 : (3456330732661850389535414058198491327698681 : Int) * 1099511627776 ≤ (1189093456872 : Int) * 3195943773839449628380103013159744800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2050707362149661973607053959930083241836544 rfl
  have hBridge19 : (rup (q11EdgeS003G010082F03LogArgument / pow2z q11EdgeS003G010082F03LogK)) = N3.frac (1189093456872) 1099511627776 := root129_rup_cert (1189093456872 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082F03LogUp = N3.frac (148636682109) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1189093456872 : Int) * 137438953472 = (148636682109 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G010082F03LogArgument / pow2z q11EdgeS003G010082F03LogK)) = q11EdgeS003G010082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082F03LogY_exact : logCoordinate q11EdgeS003G010082F03LogDown = q11EdgeS003G010082F03LogY := by
  have hBridge1 : q11EdgeS003G010082F03LogDown = N3.frac (1189093456871) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1189093456871 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (89581829095 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G010082F03LogDown - (1 : Rat)) = N3.frac (89581829095) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1189093456871 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2288605084647 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G010082F03LogDown + (1 : Rat)) = N3.frac (2288605084647) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89581829095 : Int) * 1099511627776 * (2288605084647 : Int) = (89581829095 : Int) * 1099511627776 * (2288605084647 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G010082F03LogDown - (1 : Rat)) / (q11EdgeS003G010082F03LogDown + (1 : Rat))) = N3.frac (89581829095) (2288605084647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G010082F03LogDown = ((q11EdgeS003G010082F03LogDown - (1 : Rat)) / (q11EdgeS003G010082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G010082F03LogDown = N3.frac (89581829095) (2288605084647) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G010082F03LogY = N3.frac (89581829095) (2288605084647) := rfl
  have hInt23 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89581829095 : Int) * 2288605084647 = (89581829095 : Int) * 2288605084647 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G010082F03LogDown = q11EdgeS003G010082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G010082F03LogH0 : Rat := ((438215790440130990711311788013511979756435451360525017215424802555545191625542843021031075646813226069333852020084511238636 : Rat) / 437991896443689759573792532977695795892466780093480767131567703124806538456001850778915932649145709008228512806356092323561)
def q11EdgeS003G010082F03LogH1 : Rat := ((27899896813654140886386056426063554106933197896746229349916481594440267295824842705643754601363123 : Rat) / 83622733227291082019293586206648435073404276378069410693231611340846956392642648196358395511771129)
def q11EdgeS003G010082F03LogH2 : Rat := ((15982997568973219872651318393552531282079701183695586277440821848450962656 : Rat) / 79827521572670390353891848309787616591721516808107984532303042446257871405)
def q11EdgeS003G010082F03LogH3 : Rat := ((435974167726433024778417130408898725839628624987 : Rat) / 3048182212898753604723879643711238834363529469209)
def q11EdgeS003G010082F03LogH4 : Rat := ((64744185976575953403964 : Rat) / 581968137052455781679401)
def q11EdgeS003G010082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082F03LogP1 : Rat := ((8024904104005788519025 : Rat) / 5237713233472102035114609)
def q11EdgeS003G010082F03LogP2 : Rat := ((64399085878488947436159642664152502786950625 : Rat) / 27433639916088782442514916793401149509271765222881)
def q11EdgeS003G010082F03LogP3 : Rat := ((516796488560507174932878036525217348361370156655748629214548140625 : Rat) / 143689538830806702637005326957617709865098730254594372158145476403264168529)
def q11EdgeS003G010082F03LogP4 : Rat := ((4147242261984994566746384570488426565969587910723089933503070701522957707718786187890625 : Rat) / 752604599045619738173642275859835915660638487402624696239084502067622607533783833767225559605940161)
def q11EdgeS003G010082F03LogP5 : Rat := ((33281221448509632475835547642188984713188211474669940392122509776840610868542605494267392248823512107431640625 : Rat) / 3941927067993207836164132796799262163032201020841326904184109328123258846104016657010243393842311381074056615257204830912049)
def q11EdgeS003G010082F03LogP6 : Rat := ((267078610588470423322394303168372038888755446018156420828706148234503759420808549710204525176888227811091314184716810895644775390625 : Rat) / 20646683569409907228669131414731462720224070941351097229035257866593103576954428356939310699020273203079640743957447520301221510147839227385714023841)
theorem q11EdgeS003G010082F03LogH6_exact : hsum (q11EdgeS003G010082F03LogY ^ 2) 6 0 = q11EdgeS003G010082F03LogH6 := by
  have hBridge1 : q11EdgeS003G010082F03LogY = N3.frac (89581829095) (2288605084647) := rfl
  have hInt2 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89581829095 : Int) * (89581829095 : Int) * (5237713233472102035114609 : Int) = (8024904104005788519025 : Int) * 2288605084647 * 2288605084647 := rfl
  have hBridge6 : (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) = N3.frac (8024904104005788519025) (5237713233472102035114609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F03LogY ^ 2) = (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) := pow_two q11EdgeS003G010082F03LogY
  have hBridge8 : (q11EdgeS003G010082F03LogY ^ 2) = N3.frac (8024904104005788519025) (5237713233472102035114609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G010082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G010082F03LogH5_exact : hsum (q11EdgeS003G010082F03LogY ^ 2) 5 1 = q11EdgeS003G010082F03LogH5 := by
  have hBridge1 : q11EdgeS003G010082F03LogY = N3.frac (89581829095) (2288605084647) := rfl
  have hInt2 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89581829095 : Int) * (89581829095 : Int) * (5237713233472102035114609 : Int) = (8024904104005788519025 : Int) * 2288605084647 * 2288605084647 := rfl
  have hBridge6 : (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) = N3.frac (8024904104005788519025) (5237713233472102035114609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F03LogY ^ 2) = (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) := pow_two q11EdgeS003G010082F03LogY
  have hBridge8 : (q11EdgeS003G010082F03LogY ^ 2) = N3.frac (8024904104005788519025) (5237713233472102035114609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8024904104005788519025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5237713233472102035114609 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G010082F03LogY ^ 2) * q11EdgeS003G010082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082F03LogY ^ 2) * q11EdgeS003G010082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082F03LogY ^ 2) * q11EdgeS003G010082F03LogH6)) = q11EdgeS003G010082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F03LogY ^ 2) 5 0 q11EdgeS003G010082F03LogH6 q11EdgeS003G010082F03LogH5 q11EdgeS003G010082F03LogH6_exact hBridge32
theorem q11EdgeS003G010082F03LogH4_exact : hsum (q11EdgeS003G010082F03LogY ^ 2) 4 2 = q11EdgeS003G010082F03LogH4 := by
  have hBridge1 : q11EdgeS003G010082F03LogY = N3.frac (89581829095) (2288605084647) := rfl
  have hInt2 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89581829095 : Int) * (89581829095 : Int) * (5237713233472102035114609 : Int) = (8024904104005788519025 : Int) * 2288605084647 * 2288605084647 := rfl
  have hBridge6 : (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) = N3.frac (8024904104005788519025) (5237713233472102035114609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F03LogY ^ 2) = (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) := pow_two q11EdgeS003G010082F03LogY
  have hBridge8 : (q11EdgeS003G010082F03LogY ^ 2) = N3.frac (8024904104005788519025) (5237713233472102035114609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F03LogH4 = N3.frac (64744185976575953403964) (581968137052455781679401) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8024904104005788519025 : Int) * (1 : Int) * (5237713233472102035114609 : Int) = (729536736727798956275 : Int) * 5237713233472102035114609 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G010082F03LogY ^ 2) * q11EdgeS003G010082F03LogH5) = N3.frac (729536736727798956275) (5237713233472102035114609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (581968137052455781679401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5237713233472102035114609 + (729536736727798956275 : Int) * 9) * (581968137052455781679401 : Int) = (64744185976575953403964 : Int) * 9 * 5237713233472102035114609 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082F03LogY ^ 2) * q11EdgeS003G010082F03LogH5)) = N3.frac (64744185976575953403964) (581968137052455781679401) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (581968137052455781679401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (581968137052455781679401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64744185976575953403964 : Int) * 581968137052455781679401 = (64744185976575953403964 : Int) * 581968137052455781679401 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082F03LogY ^ 2) * q11EdgeS003G010082F03LogH5)) = q11EdgeS003G010082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F03LogY ^ 2) 4 1 q11EdgeS003G010082F03LogH5 q11EdgeS003G010082F03LogH4 q11EdgeS003G010082F03LogH5_exact hBridge32
theorem q11EdgeS003G010082F03LogH3_exact : hsum (q11EdgeS003G010082F03LogY ^ 2) 3 3 = q11EdgeS003G010082F03LogH3 := by
  have hBridge1 : q11EdgeS003G010082F03LogY = N3.frac (89581829095) (2288605084647) := rfl
  have hInt2 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89581829095 : Int) * (89581829095 : Int) * (5237713233472102035114609 : Int) = (8024904104005788519025 : Int) * 2288605084647 * 2288605084647 := rfl
  have hBridge6 : (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) = N3.frac (8024904104005788519025) (5237713233472102035114609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F03LogY ^ 2) = (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) := pow_two q11EdgeS003G010082F03LogY
  have hBridge8 : (q11EdgeS003G010082F03LogY ^ 2) = N3.frac (8024904104005788519025) (5237713233472102035114609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F03LogH3 = N3.frac (435974167726433024778417130408898725839628624987) (3048182212898753604723879643711238834363529469209) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F03LogH4 = N3.frac (64744185976575953403964) (581968137052455781679401) := rfl
  have hInt19 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (581968137052455781679401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3048182212898753604723879643711238834363529469209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8024904104005788519025 : Int) * (64744185976575953403964 : Int) * (3048182212898753604723879643711238834363529469209 : Int) = (519565883753938389291467021578892359124415100 : Int) * 5237713233472102035114609 * 581968137052455781679401 := rfl
  have hBridge23 : ((q11EdgeS003G010082F03LogY ^ 2) * q11EdgeS003G010082F03LogH4) = N3.frac (519565883753938389291467021578892359124415100) (3048182212898753604723879643711238834363529469209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3048182212898753604723879643711238834363529469209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3048182212898753604723879643711238834363529469209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3048182212898753604723879643711238834363529469209 + (519565883753938389291467021578892359124415100 : Int) * 7) * (3048182212898753604723879643711238834363529469209 : Int) = (435974167726433024778417130408898725839628624987 : Int) * 7 * 3048182212898753604723879643711238834363529469209 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082F03LogY ^ 2) * q11EdgeS003G010082F03LogH4)) = N3.frac (435974167726433024778417130408898725839628624987) (3048182212898753604723879643711238834363529469209) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3048182212898753604723879643711238834363529469209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3048182212898753604723879643711238834363529469209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (435974167726433024778417130408898725839628624987 : Int) * 3048182212898753604723879643711238834363529469209 = (435974167726433024778417130408898725839628624987 : Int) * 3048182212898753604723879643711238834363529469209 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082F03LogY ^ 2) * q11EdgeS003G010082F03LogH4)) = q11EdgeS003G010082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F03LogY ^ 2) 3 2 q11EdgeS003G010082F03LogH4 q11EdgeS003G010082F03LogH3 q11EdgeS003G010082F03LogH4_exact hBridge32
theorem q11EdgeS003G010082F03LogH2_exact : hsum (q11EdgeS003G010082F03LogY ^ 2) 2 4 = q11EdgeS003G010082F03LogH2 := by
  have hBridge1 : q11EdgeS003G010082F03LogY = N3.frac (89581829095) (2288605084647) := rfl
  have hInt2 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89581829095 : Int) * (89581829095 : Int) * (5237713233472102035114609 : Int) = (8024904104005788519025 : Int) * 2288605084647 * 2288605084647 := rfl
  have hBridge6 : (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) = N3.frac (8024904104005788519025) (5237713233472102035114609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F03LogY ^ 2) = (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) := pow_two q11EdgeS003G010082F03LogY
  have hBridge8 : (q11EdgeS003G010082F03LogY ^ 2) = N3.frac (8024904104005788519025) (5237713233472102035114609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F03LogH2 = N3.frac (15982997568973219872651318393552531282079701183695586277440821848450962656) (79827521572670390353891848309787616591721516808107984532303042446257871405) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F03LogH3 = N3.frac (435974167726433024778417130408898725839628624987) (3048182212898753604723879643711238834363529469209) := rfl
  have hInt19 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3048182212898753604723879643711238834363529469209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15965504314534078070778369661957523318344303361621596906460608489251574281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8024904104005788519025 : Int) * (435974167726433024778417130408898725839628624987 : Int) * (15965504314534078070778369661957523318344303361621596906460608489251574281 : Int) = (3498650887828360374589746319001592747079564414797874196042671839877675 : Int) * 5237713233472102035114609 * 3048182212898753604723879643711238834363529469209 := rfl
  have hBridge23 : ((q11EdgeS003G010082F03LogY ^ 2) * q11EdgeS003G010082F03LogH3) = N3.frac (3498650887828360374589746319001592747079564414797874196042671839877675) (15965504314534078070778369661957523318344303361621596906460608489251574281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15965504314534078070778369661957523318344303361621596906460608489251574281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (79827521572670390353891848309787616591721516808107984532303042446257871405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15965504314534078070778369661957523318344303361621596906460608489251574281 + (3498650887828360374589746319001592747079564414797874196042671839877675 : Int) * 5) * (79827521572670390353891848309787616591721516808107984532303042446257871405 : Int) = (15982997568973219872651318393552531282079701183695586277440821848450962656 : Int) * 5 * 15965504314534078070778369661957523318344303361621596906460608489251574281 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082F03LogY ^ 2) * q11EdgeS003G010082F03LogH3)) = N3.frac (15982997568973219872651318393552531282079701183695586277440821848450962656) (79827521572670390353891848309787616591721516808107984532303042446257871405) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79827521572670390353891848309787616591721516808107984532303042446257871405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79827521572670390353891848309787616591721516808107984532303042446257871405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15982997568973219872651318393552531282079701183695586277440821848450962656 : Int) * 79827521572670390353891848309787616591721516808107984532303042446257871405 = (15982997568973219872651318393552531282079701183695586277440821848450962656 : Int) * 79827521572670390353891848309787616591721516808107984532303042446257871405 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082F03LogY ^ 2) * q11EdgeS003G010082F03LogH3)) = q11EdgeS003G010082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F03LogY ^ 2) 2 3 q11EdgeS003G010082F03LogH3 q11EdgeS003G010082F03LogH2 q11EdgeS003G010082F03LogH3_exact hBridge32
theorem q11EdgeS003G010082F03LogH1_exact : hsum (q11EdgeS003G010082F03LogY ^ 2) 1 5 = q11EdgeS003G010082F03LogH1 := by
  have hBridge1 : q11EdgeS003G010082F03LogY = N3.frac (89581829095) (2288605084647) := rfl
  have hInt2 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89581829095 : Int) * (89581829095 : Int) * (5237713233472102035114609 : Int) = (8024904104005788519025 : Int) * 2288605084647 * 2288605084647 := rfl
  have hBridge6 : (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) = N3.frac (8024904104005788519025) (5237713233472102035114609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F03LogY ^ 2) = (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) := pow_two q11EdgeS003G010082F03LogY
  have hBridge8 : (q11EdgeS003G010082F03LogY ^ 2) = N3.frac (8024904104005788519025) (5237713233472102035114609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F03LogH1 = N3.frac (27899896813654140886386056426063554106933197896746229349916481594440267295824842705643754601363123) (83622733227291082019293586206648435073404276378069410693231611340846956392642648196358395511771129) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F03LogH2 = N3.frac (15982997568973219872651318393552531282079701183695586277440821848450962656) (79827521572670390353891848309787616591721516808107984532303042446257871405) := rfl
  have hInt19 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79827521572670390353891848309787616591721516808107984532303042446257871405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83622733227291082019293586206648435073404276378069410693231611340846956392642648196358395511771129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8024904104005788519025 : Int) * (15982997568973219872651318393552531282079701183695586277440821848450962656 : Int) * (83622733227291082019293586206648435073404276378069410693231611340846956392642648196358395511771129 : Int) = (25652404557113546621527690514075749131772437389759118839277814157948498277293306857622764106080 : Int) * 5237713233472102035114609 * 79827521572670390353891848309787616591721516808107984532303042446257871405 := rfl
  have hBridge23 : ((q11EdgeS003G010082F03LogY ^ 2) * q11EdgeS003G010082F03LogH2) = N3.frac (25652404557113546621527690514075749131772437389759118839277814157948498277293306857622764106080) (83622733227291082019293586206648435073404276378069410693231611340846956392642648196358395511771129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83622733227291082019293586206648435073404276378069410693231611340846956392642648196358395511771129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83622733227291082019293586206648435073404276378069410693231611340846956392642648196358395511771129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83622733227291082019293586206648435073404276378069410693231611340846956392642648196358395511771129 + (25652404557113546621527690514075749131772437389759118839277814157948498277293306857622764106080 : Int) * 3) * (83622733227291082019293586206648435073404276378069410693231611340846956392642648196358395511771129 : Int) = (27899896813654140886386056426063554106933197896746229349916481594440267295824842705643754601363123 : Int) * 3 * 83622733227291082019293586206648435073404276378069410693231611340846956392642648196358395511771129 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082F03LogY ^ 2) * q11EdgeS003G010082F03LogH2)) = N3.frac (27899896813654140886386056426063554106933197896746229349916481594440267295824842705643754601363123) (83622733227291082019293586206648435073404276378069410693231611340846956392642648196358395511771129) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83622733227291082019293586206648435073404276378069410693231611340846956392642648196358395511771129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83622733227291082019293586206648435073404276378069410693231611340846956392642648196358395511771129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27899896813654140886386056426063554106933197896746229349916481594440267295824842705643754601363123 : Int) * 83622733227291082019293586206648435073404276378069410693231611340846956392642648196358395511771129 = (27899896813654140886386056426063554106933197896746229349916481594440267295824842705643754601363123 : Int) * 83622733227291082019293586206648435073404276378069410693231611340846956392642648196358395511771129 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082F03LogY ^ 2) * q11EdgeS003G010082F03LogH2)) = q11EdgeS003G010082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F03LogY ^ 2) 1 4 q11EdgeS003G010082F03LogH2 q11EdgeS003G010082F03LogH1 q11EdgeS003G010082F03LogH2_exact hBridge32
theorem q11EdgeS003G010082F03LogH0_exact : hsum (q11EdgeS003G010082F03LogY ^ 2) 0 6 = q11EdgeS003G010082F03LogH0 := by
  have hBridge1 : q11EdgeS003G010082F03LogY = N3.frac (89581829095) (2288605084647) := rfl
  have hInt2 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89581829095 : Int) * (89581829095 : Int) * (5237713233472102035114609 : Int) = (8024904104005788519025 : Int) * 2288605084647 * 2288605084647 := rfl
  have hBridge6 : (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) = N3.frac (8024904104005788519025) (5237713233472102035114609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F03LogY ^ 2) = (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) := pow_two q11EdgeS003G010082F03LogY
  have hBridge8 : (q11EdgeS003G010082F03LogY ^ 2) = N3.frac (8024904104005788519025) (5237713233472102035114609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F03LogH0 = N3.frac (438215790440130990711311788013511979756435451360525017215424802555545191625542843021031075646813226069333852020084511238636) (437991896443689759573792532977695795892466780093480767131567703124806538456001850778915932649145709008228512806356092323561) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F03LogH1 = N3.frac (27899896813654140886386056426063554106933197896746229349916481594440267295824842705643754601363123) (83622733227291082019293586206648435073404276378069410693231611340846956392642648196358395511771129) := rfl
  have hInt19 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83622733227291082019293586206648435073404276378069410693231611340846956392642648196358395511771129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (437991896443689759573792532977695795892466780093480767131567703124806538456001850778915932649145709008228512806356092323561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8024904104005788519025 : Int) * (27899896813654140886386056426063554106933197896746229349916481594440267295824842705643754601363123 : Int) * (437991896443689759573792532977695795892466780093480767131567703124806538456001850778915932649145709008228512806356092323561 : Int) = (223893996441231137519255035816183863968671267044250083857099430738653169540992242115142997667517061105339213728418915075 : Int) * 5237713233472102035114609 * 83622733227291082019293586206648435073404276378069410693231611340846956392642648196358395511771129 := rfl
  have hBridge23 : ((q11EdgeS003G010082F03LogY ^ 2) * q11EdgeS003G010082F03LogH1) = N3.frac (223893996441231137519255035816183863968671267044250083857099430738653169540992242115142997667517061105339213728418915075) (437991896443689759573792532977695795892466780093480767131567703124806538456001850778915932649145709008228512806356092323561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (437991896443689759573792532977695795892466780093480767131567703124806538456001850778915932649145709008228512806356092323561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (437991896443689759573792532977695795892466780093480767131567703124806538456001850778915932649145709008228512806356092323561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 437991896443689759573792532977695795892466780093480767131567703124806538456001850778915932649145709008228512806356092323561 + (223893996441231137519255035816183863968671267044250083857099430738653169540992242115142997667517061105339213728418915075 : Int) * 1) * (437991896443689759573792532977695795892466780093480767131567703124806538456001850778915932649145709008228512806356092323561 : Int) = (438215790440130990711311788013511979756435451360525017215424802555545191625542843021031075646813226069333852020084511238636 : Int) * 1 * 437991896443689759573792532977695795892466780093480767131567703124806538456001850778915932649145709008228512806356092323561 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082F03LogY ^ 2) * q11EdgeS003G010082F03LogH1)) = N3.frac (438215790440130990711311788013511979756435451360525017215424802555545191625542843021031075646813226069333852020084511238636) (437991896443689759573792532977695795892466780093480767131567703124806538456001850778915932649145709008228512806356092323561) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (437991896443689759573792532977695795892466780093480767131567703124806538456001850778915932649145709008228512806356092323561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (437991896443689759573792532977695795892466780093480767131567703124806538456001850778915932649145709008228512806356092323561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (438215790440130990711311788013511979756435451360525017215424802555545191625542843021031075646813226069333852020084511238636 : Int) * 437991896443689759573792532977695795892466780093480767131567703124806538456001850778915932649145709008228512806356092323561 = (438215790440130990711311788013511979756435451360525017215424802555545191625542843021031075646813226069333852020084511238636 : Int) * 437991896443689759573792532977695795892466780093480767131567703124806538456001850778915932649145709008228512806356092323561 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082F03LogY ^ 2) * q11EdgeS003G010082F03LogH1)) = q11EdgeS003G010082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F03LogY ^ 2) 0 5 q11EdgeS003G010082F03LogH1 q11EdgeS003G010082F03LogH0 q11EdgeS003G010082F03LogH1_exact hBridge32
theorem q11EdgeS003G010082F03LogP0_exact : (q11EdgeS003G010082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G010082F03LogP0 := by
  have hBridge1 : q11EdgeS003G010082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G010082F03LogP1_exact : (q11EdgeS003G010082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G010082F03LogP1 := by
  have hBridge1 : q11EdgeS003G010082F03LogP1 = N3.frac (8024904104005788519025) (5237713233472102035114609) := rfl
  have hBridge2 : q11EdgeS003G010082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082F03LogY = N3.frac (89581829095) (2288605084647) := rfl
  have hInt4 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89581829095 : Int) * (89581829095 : Int) * (5237713233472102035114609 : Int) = (8024904104005788519025 : Int) * 2288605084647 * 2288605084647 := rfl
  have hBridge8 : (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) = N3.frac (8024904104005788519025) (5237713233472102035114609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F03LogY ^ 2) = (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) := pow_two q11EdgeS003G010082F03LogY
  have hBridge10 : (q11EdgeS003G010082F03LogY ^ 2) = N3.frac (8024904104005788519025) (5237713233472102035114609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8024904104005788519025 : Int) * (5237713233472102035114609 : Int) = (8024904104005788519025 : Int) * 1 * 5237713233472102035114609 := rfl
  have hBridge15 : (q11EdgeS003G010082F03LogP0 * (q11EdgeS003G010082F03LogY ^ 2)) = N3.frac (8024904104005788519025) (5237713233472102035114609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8024904104005788519025 : Int) * 5237713233472102035114609 = (8024904104005788519025 : Int) * 5237713233472102035114609 := rfl
  have hBridge19 : (q11EdgeS003G010082F03LogP0 * (q11EdgeS003G010082F03LogY ^ 2)) = q11EdgeS003G010082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F03LogY ^ 2) 0 q11EdgeS003G010082F03LogP0 q11EdgeS003G010082F03LogP1 q11EdgeS003G010082F03LogP0_exact hBridge19
theorem q11EdgeS003G010082F03LogP2_exact : (q11EdgeS003G010082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G010082F03LogP2 := by
  have hBridge1 : q11EdgeS003G010082F03LogP2 = N3.frac (64399085878488947436159642664152502786950625) (27433639916088782442514916793401149509271765222881) := rfl
  have hBridge2 : q11EdgeS003G010082F03LogP1 = N3.frac (8024904104005788519025) (5237713233472102035114609) := rfl
  have hBridge3 : q11EdgeS003G010082F03LogY = N3.frac (89581829095) (2288605084647) := rfl
  have hInt4 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89581829095 : Int) * (89581829095 : Int) * (5237713233472102035114609 : Int) = (8024904104005788519025 : Int) * 2288605084647 * 2288605084647 := rfl
  have hBridge8 : (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) = N3.frac (8024904104005788519025) (5237713233472102035114609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F03LogY ^ 2) = (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) := pow_two q11EdgeS003G010082F03LogY
  have hBridge10 : (q11EdgeS003G010082F03LogY ^ 2) = N3.frac (8024904104005788519025) (5237713233472102035114609) := hBridge9.trans hBridge8
  have hInt11 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27433639916088782442514916793401149509271765222881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8024904104005788519025 : Int) * (8024904104005788519025 : Int) * (27433639916088782442514916793401149509271765222881 : Int) = (64399085878488947436159642664152502786950625 : Int) * 5237713233472102035114609 * 5237713233472102035114609 := rfl
  have hBridge15 : (q11EdgeS003G010082F03LogP1 * (q11EdgeS003G010082F03LogY ^ 2)) = N3.frac (64399085878488947436159642664152502786950625) (27433639916088782442514916793401149509271765222881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27433639916088782442514916793401149509271765222881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27433639916088782442514916793401149509271765222881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64399085878488947436159642664152502786950625 : Int) * 27433639916088782442514916793401149509271765222881 = (64399085878488947436159642664152502786950625 : Int) * 27433639916088782442514916793401149509271765222881 := rfl
  have hBridge19 : (q11EdgeS003G010082F03LogP1 * (q11EdgeS003G010082F03LogY ^ 2)) = q11EdgeS003G010082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F03LogY ^ 2) 1 q11EdgeS003G010082F03LogP1 q11EdgeS003G010082F03LogP2 q11EdgeS003G010082F03LogP1_exact hBridge19
theorem q11EdgeS003G010082F03LogP3_exact : (q11EdgeS003G010082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G010082F03LogP3 := by
  have hBridge1 : q11EdgeS003G010082F03LogP3 = N3.frac (516796488560507174932878036525217348361370156655748629214548140625) (143689538830806702637005326957617709865098730254594372158145476403264168529) := rfl
  have hBridge2 : q11EdgeS003G010082F03LogP2 = N3.frac (64399085878488947436159642664152502786950625) (27433639916088782442514916793401149509271765222881) := rfl
  have hBridge3 : q11EdgeS003G010082F03LogY = N3.frac (89581829095) (2288605084647) := rfl
  have hInt4 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89581829095 : Int) * (89581829095 : Int) * (5237713233472102035114609 : Int) = (8024904104005788519025 : Int) * 2288605084647 * 2288605084647 := rfl
  have hBridge8 : (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) = N3.frac (8024904104005788519025) (5237713233472102035114609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F03LogY ^ 2) = (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) := pow_two q11EdgeS003G010082F03LogY
  have hBridge10 : (q11EdgeS003G010082F03LogY ^ 2) = N3.frac (8024904104005788519025) (5237713233472102035114609) := hBridge9.trans hBridge8
  have hInt11 : (27433639916088782442514916793401149509271765222881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143689538830806702637005326957617709865098730254594372158145476403264168529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64399085878488947436159642664152502786950625 : Int) * (8024904104005788519025 : Int) * (143689538830806702637005326957617709865098730254594372158145476403264168529 : Int) = (516796488560507174932878036525217348361370156655748629214548140625 : Int) * 27433639916088782442514916793401149509271765222881 * 5237713233472102035114609 := rfl
  have hBridge15 : (q11EdgeS003G010082F03LogP2 * (q11EdgeS003G010082F03LogY ^ 2)) = N3.frac (516796488560507174932878036525217348361370156655748629214548140625) (143689538830806702637005326957617709865098730254594372158145476403264168529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (143689538830806702637005326957617709865098730254594372158145476403264168529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (143689538830806702637005326957617709865098730254594372158145476403264168529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (516796488560507174932878036525217348361370156655748629214548140625 : Int) * 143689538830806702637005326957617709865098730254594372158145476403264168529 = (516796488560507174932878036525217348361370156655748629214548140625 : Int) * 143689538830806702637005326957617709865098730254594372158145476403264168529 := rfl
  have hBridge19 : (q11EdgeS003G010082F03LogP2 * (q11EdgeS003G010082F03LogY ^ 2)) = q11EdgeS003G010082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F03LogY ^ 2) 2 q11EdgeS003G010082F03LogP2 q11EdgeS003G010082F03LogP3 q11EdgeS003G010082F03LogP2_exact hBridge19
theorem q11EdgeS003G010082F03LogP4_exact : (q11EdgeS003G010082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G010082F03LogP4 := by
  have hBridge1 : q11EdgeS003G010082F03LogP4 = N3.frac (4147242261984994566746384570488426565969587910723089933503070701522957707718786187890625) (752604599045619738173642275859835915660638487402624696239084502067622607533783833767225559605940161) := rfl
  have hBridge2 : q11EdgeS003G010082F03LogP3 = N3.frac (516796488560507174932878036525217348361370156655748629214548140625) (143689538830806702637005326957617709865098730254594372158145476403264168529) := rfl
  have hBridge3 : q11EdgeS003G010082F03LogY = N3.frac (89581829095) (2288605084647) := rfl
  have hInt4 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89581829095 : Int) * (89581829095 : Int) * (5237713233472102035114609 : Int) = (8024904104005788519025 : Int) * 2288605084647 * 2288605084647 := rfl
  have hBridge8 : (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) = N3.frac (8024904104005788519025) (5237713233472102035114609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F03LogY ^ 2) = (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) := pow_two q11EdgeS003G010082F03LogY
  have hBridge10 : (q11EdgeS003G010082F03LogY ^ 2) = N3.frac (8024904104005788519025) (5237713233472102035114609) := hBridge9.trans hBridge8
  have hInt11 : (143689538830806702637005326957617709865098730254594372158145476403264168529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (752604599045619738173642275859835915660638487402624696239084502067622607533783833767225559605940161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (516796488560507174932878036525217348361370156655748629214548140625 : Int) * (8024904104005788519025 : Int) * (752604599045619738173642275859835915660638487402624696239084502067622607533783833767225559605940161 : Int) = (4147242261984994566746384570488426565969587910723089933503070701522957707718786187890625 : Int) * 143689538830806702637005326957617709865098730254594372158145476403264168529 * 5237713233472102035114609 := rfl
  have hBridge15 : (q11EdgeS003G010082F03LogP3 * (q11EdgeS003G010082F03LogY ^ 2)) = N3.frac (4147242261984994566746384570488426565969587910723089933503070701522957707718786187890625) (752604599045619738173642275859835915660638487402624696239084502067622607533783833767225559605940161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (752604599045619738173642275859835915660638487402624696239084502067622607533783833767225559605940161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (752604599045619738173642275859835915660638487402624696239084502067622607533783833767225559605940161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4147242261984994566746384570488426565969587910723089933503070701522957707718786187890625 : Int) * 752604599045619738173642275859835915660638487402624696239084502067622607533783833767225559605940161 = (4147242261984994566746384570488426565969587910723089933503070701522957707718786187890625 : Int) * 752604599045619738173642275859835915660638487402624696239084502067622607533783833767225559605940161 := rfl
  have hBridge19 : (q11EdgeS003G010082F03LogP3 * (q11EdgeS003G010082F03LogY ^ 2)) = q11EdgeS003G010082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F03LogY ^ 2) 3 q11EdgeS003G010082F03LogP3 q11EdgeS003G010082F03LogP4 q11EdgeS003G010082F03LogP3_exact hBridge19
theorem q11EdgeS003G010082F03LogP5_exact : (q11EdgeS003G010082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G010082F03LogP5 := by
  have hBridge1 : q11EdgeS003G010082F03LogP5 = N3.frac (33281221448509632475835547642188984713188211474669940392122509776840610868542605494267392248823512107431640625) (3941927067993207836164132796799262163032201020841326904184109328123258846104016657010243393842311381074056615257204830912049) := rfl
  have hBridge2 : q11EdgeS003G010082F03LogP4 = N3.frac (4147242261984994566746384570488426565969587910723089933503070701522957707718786187890625) (752604599045619738173642275859835915660638487402624696239084502067622607533783833767225559605940161) := rfl
  have hBridge3 : q11EdgeS003G010082F03LogY = N3.frac (89581829095) (2288605084647) := rfl
  have hInt4 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89581829095 : Int) * (89581829095 : Int) * (5237713233472102035114609 : Int) = (8024904104005788519025 : Int) * 2288605084647 * 2288605084647 := rfl
  have hBridge8 : (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) = N3.frac (8024904104005788519025) (5237713233472102035114609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F03LogY ^ 2) = (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) := pow_two q11EdgeS003G010082F03LogY
  have hBridge10 : (q11EdgeS003G010082F03LogY ^ 2) = N3.frac (8024904104005788519025) (5237713233472102035114609) := hBridge9.trans hBridge8
  have hInt11 : (752604599045619738173642275859835915660638487402624696239084502067622607533783833767225559605940161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3941927067993207836164132796799262163032201020841326904184109328123258846104016657010243393842311381074056615257204830912049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4147242261984994566746384570488426565969587910723089933503070701522957707718786187890625 : Int) * (8024904104005788519025 : Int) * (3941927067993207836164132796799262163032201020841326904184109328123258846104016657010243393842311381074056615257204830912049 : Int) = (33281221448509632475835547642188984713188211474669940392122509776840610868542605494267392248823512107431640625 : Int) * 752604599045619738173642275859835915660638487402624696239084502067622607533783833767225559605940161 * 5237713233472102035114609 := rfl
  have hBridge15 : (q11EdgeS003G010082F03LogP4 * (q11EdgeS003G010082F03LogY ^ 2)) = N3.frac (33281221448509632475835547642188984713188211474669940392122509776840610868542605494267392248823512107431640625) (3941927067993207836164132796799262163032201020841326904184109328123258846104016657010243393842311381074056615257204830912049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3941927067993207836164132796799262163032201020841326904184109328123258846104016657010243393842311381074056615257204830912049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3941927067993207836164132796799262163032201020841326904184109328123258846104016657010243393842311381074056615257204830912049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33281221448509632475835547642188984713188211474669940392122509776840610868542605494267392248823512107431640625 : Int) * 3941927067993207836164132796799262163032201020841326904184109328123258846104016657010243393842311381074056615257204830912049 = (33281221448509632475835547642188984713188211474669940392122509776840610868542605494267392248823512107431640625 : Int) * 3941927067993207836164132796799262163032201020841326904184109328123258846104016657010243393842311381074056615257204830912049 := rfl
  have hBridge19 : (q11EdgeS003G010082F03LogP4 * (q11EdgeS003G010082F03LogY ^ 2)) = q11EdgeS003G010082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F03LogY ^ 2) 4 q11EdgeS003G010082F03LogP4 q11EdgeS003G010082F03LogP5 q11EdgeS003G010082F03LogP4_exact hBridge19
theorem q11EdgeS003G010082F03LogP6_exact : (q11EdgeS003G010082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G010082F03LogP6 := by
  have hBridge1 : q11EdgeS003G010082F03LogP6 = N3.frac (267078610588470423322394303168372038888755446018156420828706148234503759420808549710204525176888227811091314184716810895644775390625) (20646683569409907228669131414731462720224070941351097229035257866593103576954428356939310699020273203079640743957447520301221510147839227385714023841) := rfl
  have hBridge2 : q11EdgeS003G010082F03LogP5 = N3.frac (33281221448509632475835547642188984713188211474669940392122509776840610868542605494267392248823512107431640625) (3941927067993207836164132796799262163032201020841326904184109328123258846104016657010243393842311381074056615257204830912049) := rfl
  have hBridge3 : q11EdgeS003G010082F03LogY = N3.frac (89581829095) (2288605084647) := rfl
  have hInt4 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89581829095 : Int) * (89581829095 : Int) * (5237713233472102035114609 : Int) = (8024904104005788519025 : Int) * 2288605084647 * 2288605084647 := rfl
  have hBridge8 : (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) = N3.frac (8024904104005788519025) (5237713233472102035114609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F03LogY ^ 2) = (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) := pow_two q11EdgeS003G010082F03LogY
  have hBridge10 : (q11EdgeS003G010082F03LogY ^ 2) = N3.frac (8024904104005788519025) (5237713233472102035114609) := hBridge9.trans hBridge8
  have hInt11 : (3941927067993207836164132796799262163032201020841326904184109328123258846104016657010243393842311381074056615257204830912049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20646683569409907228669131414731462720224070941351097229035257866593103576954428356939310699020273203079640743957447520301221510147839227385714023841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33281221448509632475835547642188984713188211474669940392122509776840610868542605494267392248823512107431640625 : Int) * (8024904104005788519025 : Int) * (20646683569409907228669131414731462720224070941351097229035257866593103576954428356939310699020273203079640743957447520301221510147839227385714023841 : Int) = (267078610588470423322394303168372038888755446018156420828706148234503759420808549710204525176888227811091314184716810895644775390625 : Int) * 3941927067993207836164132796799262163032201020841326904184109328123258846104016657010243393842311381074056615257204830912049 * 5237713233472102035114609 := rfl
  have hBridge15 : (q11EdgeS003G010082F03LogP5 * (q11EdgeS003G010082F03LogY ^ 2)) = N3.frac (267078610588470423322394303168372038888755446018156420828706148234503759420808549710204525176888227811091314184716810895644775390625) (20646683569409907228669131414731462720224070941351097229035257866593103576954428356939310699020273203079640743957447520301221510147839227385714023841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20646683569409907228669131414731462720224070941351097229035257866593103576954428356939310699020273203079640743957447520301221510147839227385714023841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20646683569409907228669131414731462720224070941351097229035257866593103576954428356939310699020273203079640743957447520301221510147839227385714023841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (267078610588470423322394303168372038888755446018156420828706148234503759420808549710204525176888227811091314184716810895644775390625 : Int) * 20646683569409907228669131414731462720224070941351097229035257866593103576954428356939310699020273203079640743957447520301221510147839227385714023841 = (267078610588470423322394303168372038888755446018156420828706148234503759420808549710204525176888227811091314184716810895644775390625 : Int) * 20646683569409907228669131414731462720224070941351097229035257866593103576954428356939310699020273203079640743957447520301221510147839227385714023841 := rfl
  have hBridge19 : (q11EdgeS003G010082F03LogP5 * (q11EdgeS003G010082F03LogY ^ 2)) = q11EdgeS003G010082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F03LogY ^ 2) 5 q11EdgeS003G010082F03LogP5 q11EdgeS003G010082F03LogP6 q11EdgeS003G010082F03LogP5_exact hBridge19
def q11EdgeS003G010082F03LogPositive : QI := ⟨((3896736292447 : Rat) / 1099511627776), ((3896736292449 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G010082F03LogPositive_exact : logPos q11EdgeS003G010082F03LogArgument q11EdgeS003G010082F03LogK = q11EdgeS003G010082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G010082F03LogArgument q11EdgeS003G010082F03LogK q11EdgeS003G010082F03LogDown q11EdgeS003G010082F03LogUp q11EdgeS003G010082F03LogY q11EdgeS003G010082F03LogH0 q11EdgeS003G010082F03LogP6 q11EdgeS003G010082F03LogPositive
    q11EdgeS003G010082F03LogDown_exact q11EdgeS003G010082F03LogUp_exact q11EdgeS003G010082F03LogY_exact q11EdgeS003G010082F03LogH0_exact q11EdgeS003G010082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F03LogDown = N3.frac (1189093456871) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G010082F03LogUp = N3.frac (148636682109) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G010082F03LogY = N3.frac (89581829095) (2288605084647) := rfl
  have hBridge7 : q11EdgeS003G010082F03LogH0 = N3.frac (438215790440130990711311788013511979756435451360525017215424802555545191625542843021031075646813226069333852020084511238636) (437991896443689759573792532977695795892466780093480767131567703124806538456001850778915932649145709008228512806356092323561) := rfl
  have hBridge8 : q11EdgeS003G010082F03LogP6 = N3.frac (267078610588470423322394303168372038888755446018156420828706148234503759420808549710204525176888227811091314184716810895644775390625) (20646683569409907228669131414731462720224070941351097229035257866593103576954428356939310699020273203079640743957447520301221510147839227385714023841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1189093456871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1189093456870 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G010082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2288605084647 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2288605084646 rfl
  have hInt15 : (0 : Int) * 2288605084647 ≤ (89581829095 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89581829095 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G010082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (437991896443689759573792532977695795892466780093480767131567703124806538456001850778915932649145709008228512806356092323561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1002390481235210660478386538578236025921494970165476085634007998595759234348597176387069560923395066317013645970709508191787469317467967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89581829095 : Int) * (438215790440130990711311788013511979756435451360525017215424802555545191625542843021031075646813226069333852020084511238636 : Int) * (1002390481235210660478386538578236025921494970165476085634007998595759234348597176387069560923395066317013645970709508191787469317467967 : Int) = (39256172045938149239313765077085299721276100330177737321664117460354968600748404200110419309276838999128663752161231193236096912914420 : Int) * 2288605084647 * 437991896443689759573792532977695795892466780093480767131567703124806538456001850778915932649145709008228512806356092323561 := rfl
  have hBridge21 : (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogH0) = N3.frac (39256172045938149239313765077085299721276100330177737321664117460354968600748404200110419309276838999128663752161231193236096912914420) (1002390481235210660478386538578236025921494970165476085634007998595759234348597176387069560923395066317013645970709508191787469317467967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1002390481235210660478386538578236025921494970165476085634007998595759234348597176387069560923395066317013645970709508191787469317467967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1002390481235210660478386538578236025921494970165476085634007998595759234348597176387069560923395066317013645970709508191787469317467967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (39256172045938149239313765077085299721276100330177737321664117460354968600748404200110419309276838999128663752161231193236096912914420 : Int) * (1002390481235210660478386538578236025921494970165476085634007998595759234348597176387069560923395066317013645970709508191787469317467967 : Int) = (78512344091876298478627530154170599442552200660355474643328234920709937201496808400220838618553677998257327504322462386472193825828840 : Int) * 1 * 1002390481235210660478386538578236025921494970165476085634007998595759234348597176387069560923395066317013645970709508191787469317467967 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogH0)) = N3.frac (78512344091876298478627530154170599442552200660355474643328234920709937201496808400220838618553677998257327504322462386472193825828840) (1002390481235210660478386538578236025921494970165476085634007998595759234348597176387069560923395066317013645970709508191787469317467967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20646683569409907228669131414731462720224070941351097229035257866593103576954428356939310699020273203079640743957447520301221510147839227385714023841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (47252104998049184832908734686567466101592534755537760846402563475921782445242227988294588292173125093903147025907084235965037305169392764475229124051166781069127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89581829095 : Int) * (267078610588470423322394303168372038888755446018156420828706148234503759420808549710204525176888227811091314184716810895644775390625 : Int) * (47252104998049184832908734686567466101592534755537760846402563475921782445242227988294588292173125093903147025907084235965037305169392764475229124051166781069127 : Int) = (23925390448666414839529028552630720997109184082448986757654052441119051758569867686854353551891625867690608052734250614627084148872630615234375 : Int) * 2288605084647 * 20646683569409907228669131414731462720224070941351097229035257866593103576954428356939310699020273203079640743957447520301221510147839227385714023841 := rfl
  have hBridge31 : (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogP6) = N3.frac (23925390448666414839529028552630720997109184082448986757654052441119051758569867686854353551891625867690608052734250614627084148872630615234375) (47252104998049184832908734686567466101592534755537760846402563475921782445242227988294588292173125093903147025907084235965037305169392764475229124051166781069127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2288605084647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (89581829095 : Int) * (89581829095 : Int) * (5237713233472102035114609 : Int) = (8024904104005788519025 : Int) * 2288605084647 * 2288605084647 := rfl
  have hBridge36 : (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) = N3.frac (8024904104005788519025) (5237713233472102035114609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G010082F03LogY ^ 2) = (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogY) := pow_two q11EdgeS003G010082F03LogY
  have hBridge38 : (q11EdgeS003G010082F03LogY ^ 2) = N3.frac (8024904104005788519025) (5237713233472102035114609) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5237713233472102035114609 - (8024904104005788519025 : Int) * 1) * (5237713233472102035114609 : Int) = (5229688329368096246595584 : Int) * 1 * 5237713233472102035114609 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G010082F03LogY ^ 2)) = N3.frac (5229688329368096246595584) (5237713233472102035114609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (47252104998049184832908734686567466101592534755537760846402563475921782445242227988294588292173125093903147025907084235965037305169392764475229124051166781069127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5237713233472102035114609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (47179708210669057818534196713635179978502333481085511384312978417861204159731366527537194517871098213531183599933734383268778458635570810573793488035340512919552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5229688329368096246595584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (23925390448666414839529028552630720997109184082448986757654052441119051758569867686854353551891625867690608052734250614627084148872630615234375 : Int) * 5237713233472102035114609 * (47179708210669057818534196713635179978502333481085511384312978417861204159731366527537194517871098213531183599933734383268778458635570810573793488035340512919552 : Int) = (23925390448666414839529028552630720997109184082448986757654052441119051758569867686854353551891625867690608052734250614627084148872630615234375 : Int) * 47252104998049184832908734686567466101592534755537760846402563475921782445242227988294588292173125093903147025907084235965037305169392764475229124051166781069127 * (5229688329368096246595584 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogP6) / ((1 : Rat) - (q11EdgeS003G010082F03LogY ^ 2))) = N3.frac (23925390448666414839529028552630720997109184082448986757654052441119051758569867686854353551891625867690608052734250614627084148872630615234375) (47179708210669057818534196713635179978502333481085511384312978417861204159731366527537194517871098213531183599933734383268778458635570810573793488035340512919552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (47179708210669057818534196713635179978502333481085511384312978417861204159731366527537194517871098213531183599933734383268778458635570810573793488035340512919552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (23925390448666414839529028552630720997109184082448986757654052441119051758569867686854353551891625867690608052734250614627084148872630615234375 : Int) * (23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 : Int) = (23925390448666414839529028552630720997109184082448986757654052441119051758569867686854353551891625867690608052734250614627084148872630615234375 : Int) * 1 * 47179708210669057818534196713635179978502333481085511384312978417861204159731366527537194517871098213531183599933734383268778458635570810573793488035340512919552 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogP6) / ((1 : Rat) - (q11EdgeS003G010082F03LogY ^ 2)))) = N3.frac (23925390448666414839529028552630720997109184082448986757654052441119051758569867686854353551891625867690608052734250614627084148872630615234375) (23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G010082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G010082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G010082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G010082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((148636682109 : Int) * 1099511627776 - (1189093456871 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G010082F03LogUp - q11EdgeS003G010082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1189093456871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1189093456871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1189093456871 : Int) = (1 : Int) * 1099511627776 * (1189093456871 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G010082F03LogUp - q11EdgeS003G010082F03LogDown) / q11EdgeS003G010082F03LogDown) = N3.frac (1) (1189093456871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1002390481235210660478386538578236025921494970165476085634007998595759234348597176387069560923395066317013645970709508191787469317467967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((78512344091876298478627530154170599442552200660355474643328234920709937201496808400220838618553677998257327504322462386472193825828840 : Int) * 23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 - (23925390448666414839529028552630720997109184082448986757654052441119051758569867686854353551891625867690608052734250614627084148872630615234375 : Int) * 1002390481235210660478386538578236025921494970165476085634007998595759234348597176387069560923395066317013645970709508191787469317467967) * (23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 : Int) = (1847677903238779540741287260362596769037328661499267187283715518054889840277817545403199330748258991542586906512758543476844812118802153480108301312806262057145 : Int) * 1002390481235210660478386538578236025921494970165476085634007998595759234348597176387069560923395066317013645970709508191787469317467967 * 23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogP6) / ((1 : Rat) - (q11EdgeS003G010082F03LogY ^ 2))))) = N3.frac (1847677903238779540741287260362596769037328661499267187283715518054889840277817545403199330748258991542586906512758543476844812118802153480108301312806262057145) (23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G010082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2249703798802807703901967845613249777722469972662234849181794091122684677111213995339259839910082731892165355679213256038130686694887676743211435701148057600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1847677903238779540741287260362596769037328661499267187283715518054889840277817545403199330748258991542586906512758543476844812118802153480108301312806262057145 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776) * (2249703798802807703901967845613249777722469972662234849181794091122684677111213995339259839910082731892165355679213256038130686694887676743211435701148057600000000000000000000 : Int) = (7973087522306840769934011957777386921577043518150492896826474386236218912837822047913328642686645069626488862576182873026290353639421758253074048001370146670867792749656207721 : Int) * 23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogP6) / ((1 : Rat) - (q11EdgeS003G010082F03LogY ^ 2))))) + ((q11EdgeS003G010082F03LogK : Rat) * L2.lo)) = N3.frac (7973087522306840769934011957777386921577043518150492896826474386236218912837822047913328642686645069626488862576182873026290353639421758253074048001370146670867792749656207721) (2249703798802807703901967845613249777722469972662234849181794091122684677111213995339259839910082731892165355679213256038130686694887676743211435701148057600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1002390481235210660478386538578236025921494970165476085634007998595759234348597176387069560923395066317013645970709508191787469317467967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((78512344091876298478627530154170599442552200660355474643328234920709937201496808400220838618553677998257327504322462386472193825828840 : Int) * 23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 + (23925390448666414839529028552630720997109184082448986757654052441119051758569867686854353551891625867690608052734250614627084148872630615234375 : Int) * 1002390481235210660478386538578236025921494970165476085634007998595759234348597176387069560923395066317013645970709508191787469317467967) * (23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 : Int) = (1847677903238779588592068157695426448095385766760709181502083682952863355585922427641302847887994365251294010296010278858060917587303382734276599058067492525895 : Int) * 1002390481235210660478386538578236025921494970165476085634007998595759234348597176387069560923395066317013645970709508191787469317467967 * 23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogP6) / ((1 : Rat) - (q11EdgeS003G010082F03LogY ^ 2))))) = N3.frac (1847677903238779588592068157695426448095385766760709181502083682952863355585922427641302847887994365251294010296010278858060917587303382734276599058067492525895) (23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1189093456871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1847677903238779588592068157695426448095385766760709181502083682952863355585922427641302847887994365251294010296010278858060917587303382734276599058067492525895 : Int) * 1189093456871 + (1 : Int) * 23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776) * (23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 : Int) = (1847677903258618108406489857911145907465554852005287210272696387958745435849264916484748619471760721635543637094128127434301186696756050376393798539991826650951 : Int) * 23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 * 1189093456871 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogP6) / ((1 : Rat) - (q11EdgeS003G010082F03LogY ^ 2))))) + ((q11EdgeS003G010082F03LogUp - q11EdgeS003G010082F03LogDown) / q11EdgeS003G010082F03LogDown)) = N3.frac (1847677903258618108406489857911145907465554852005287210272696387958745435849264916484748619471760721635543637094128127434301186696756050376393798539991826650951) (23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G010082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2249703798802807703901967845613249777722469972662234849181794091122684677111213995339259839910082731892165355679213256038130686694887676743211435701148057600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1847677903258618108406489857911145907465554852005287210272696387958745435849264916484748619471760721635543637094128127434301186696756050376393798539991826650951 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776) * (2249703798802807703901967845613249777722469972662234849181794091122684677111213995339259839910082731892165355679213256038130686694887676743211435701148057600000000000000000000 : Int) = (7973087522308732723190919599004653403260255958859617268635025860197721882010512422013651585336756282014699132206238045898002497878636486880704037947141792371345438978454916759 : Int) * 23589854105334528909267098356817589989251166740542755692156489208930602079865683263768597258935549106765591799966867191634389229317785405286896744017670256459776 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogP6) / ((1 : Rat) - (q11EdgeS003G010082F03LogY ^ 2))))) + ((q11EdgeS003G010082F03LogUp - q11EdgeS003G010082F03LogDown) / q11EdgeS003G010082F03LogDown)) + ((q11EdgeS003G010082F03LogK : Rat) * L2.hi)) = N3.frac (7973087522308732723190919599004653403260255958859617268635025860197721882010512422013651585336756282014699132206238045898002497878636486880704037947141792371345438978454916759) (2249703798802807703901967845613249777722469972662234849181794091122684677111213995339259839910082731892165355679213256038130686694887676743211435701148057600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2249703798802807703901967845613249777722469972662234849181794091122684677111213995339259839910082731892165355679213256038130686694887676743211435701148057600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3896736292447 : Int) * 2249703798802807703901967845613249777722469972662234849181794091122684677111213995339259839910082731892165355679213256038130686694887676743211435701148057600000000000000000000 ≤ (7973087522306840769934011957777386921577043518150492896826474386236218912837822047913328642686645069626488862576182873026290353639421758253074048001370146670867792749656207721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1324676133343449939680245285744278640115773512539958888573222398381436914280513574459251874872072522597080729908521840992545398778251043544435570738113177466707815699889258496 rfl
  have hInt114 : (7973087522306840769934011957777386921577043518150492896826474386236218912837822047913328642686645069626488862576182873026290353639421758253074048001370146670867792749656207721 : Int) * 1099511627776 < ((3896736292447 : Int)+1) * 2249703798802807703901967845613249777722469972662234849181794091122684677111213995339259839910082731892165355679213256038130686694887676743211435701148057600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 925027665459357764221722559868971137606696460122275960608571692741247762830700420880007965038010209295084625770691415045585287916636633198775864963034880133292184300110741503 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogP6) / ((1 : Rat) - (q11EdgeS003G010082F03LogY ^ 2))))) + ((q11EdgeS003G010082F03LogK : Rat) * L2.lo))) = N3.frac (3896736292447) 1099511627776 := root129_rdn_cert (3896736292447 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2249703798802807703901967845613249777722469972662234849181794091122684677111213995339259839910082731892165355679213256038130686694887676743211435701148057600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3896736292449 : Int)-1) * 2249703798802807703901967845613249777722469972662234849181794091122684677111213995339259839910082731892165355679213256038130686694887676743211435701148057600000000000000000000 < (7973087522308732723190919599004653403260255958859617268635025860197721882010512422013651585336756282014699132206238045898002497878636486880704037947141792371345438978454916759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1155196939719267557662653070564427919296529322731600211487637101780693509461769779622066395351919783006735831094604721520702117442920181111120267555493665594244119118672297983 rfl
  have hInt118 : (7973087522308732723190919599004653403260255958859617268635025860197721882010512422013651585336756282014699132206238045898002497878636486880704037947141792371345438978454916759 : Int) * 1099511627776 ≤ (3896736292449 : Int) * 2249703798802807703901967845613249777722469972662234849181794091122684677111213995339259839910082731892165355679213256038130686694887676743211435701148057600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1094506859083540146239314775048821858425940649930634637694156989341991167649444215717193444558162948885429524584608534517428569251967495632091168145654392005755880881327702016 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogP6) / ((1 : Rat) - (q11EdgeS003G010082F03LogY ^ 2))))) + ((q11EdgeS003G010082F03LogUp - q11EdgeS003G010082F03LogDown) / q11EdgeS003G010082F03LogDown)) + ((q11EdgeS003G010082F03LogK : Rat) * L2.hi))) = N3.frac (3896736292449) 1099511627776 := root129_rup_cert (3896736292449 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G010082F03LogPositive.lo = N3.frac (3896736292447) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G010082F03LogPositive.hi = N3.frac (3896736292449) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3896736292447 : Int) * 1099511627776 = (3896736292447 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogP6) / ((1 : Rat) - (q11EdgeS003G010082F03LogY ^ 2))))) + ((q11EdgeS003G010082F03LogK : Rat) * L2.lo))) = q11EdgeS003G010082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3896736292449 : Int) * 1099511627776 = (3896736292449 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082F03LogY * q11EdgeS003G010082F03LogP6) / ((1 : Rat) - (q11EdgeS003G010082F03LogY ^ 2))))) + ((q11EdgeS003G010082F03LogUp - q11EdgeS003G010082F03LogDown) / q11EdgeS003G010082F03LogDown)) + ((q11EdgeS003G010082F03LogK : Rat) * L2.hi))) = q11EdgeS003G010082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G010082F03LogValue : QI := ⟨((3896736292447 : Rat) / 1099511627776), ((3896736292449 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G010082F03LogValue_exact : logI q11EdgeS003G010082F03LogArgument = q11EdgeS003G010082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G010082F03LogArgument q11EdgeS003G010082F03LogK q11EdgeS003G010082F03LogPositive q11EdgeS003G010082F03LogValue q11EdgeS003G010082F03LogK_exact q11EdgeS003G010082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F03LogArgument = N3.frac (3456330732661850389535414058198491327698681) (99873242932482800886878219161242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99873242932482800886878219161242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99873242932482800886878219161242024999999 rfl
  have hInt7 : (0 : Int) * 99873242932482800886878219161242025000000 < (3456330732661850389535414058198491327698681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3456330732661850389535414058198491327698680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G010082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082F03LogPositive.lo = N3.frac (3896736292447) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G010082F03LogPositive.hi = N3.frac (3896736292449) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G010082F03LogValue.lo = N3.frac (3896736292447) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G010082F03LogValue.hi = N3.frac (3896736292449) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3896736292447 : Int) * 1099511627776 = (3896736292447 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G010082F03LogPositive.lo = q11EdgeS003G010082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3896736292449 : Int) * 1099511627776 = (3896736292449 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G010082F03LogPositive.hi = q11EdgeS003G010082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G010082F03AtanMagnitude : Rat := ((1857565689053734022709 : Rat) / 76029228012500000000)
def q11EdgeS003G010082F03AtanReduced : Rat := ((76029228012500000000 : Rat) / 1857565689053734022709)
def q11EdgeS003G010082F03AtanRatio : Rat := ((76029228012500000000 : Rat) / 1857565689053734022709)
def q11EdgeS003G010082F03AtanDown : Rat := ((45002457109 : Rat) / 1099511627776)
def q11EdgeS003G010082F03AtanUp : Rat := ((22501228555 : Rat) / 549755813888)
def q11EdgeS003G010082F03AtanIndex : Nat := 0
theorem q11EdgeS003G010082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G010082F03AtanArgument = q11EdgeS003G010082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G010082F03AtanArgument = N3.frac (1857565689053734022709) (76029228012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt5 : (0 : Int) * 76029228012500000000 ≤ (1857565689053734022709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1857565689053734022709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G010082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G010082F03AtanMagnitude = N3.frac (1857565689053734022709) (76029228012500000000) := rfl
  have hInt8 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1857565689053734022709 : Int) * 76029228012500000000 = (1857565689053734022709 : Int) * 76029228012500000000 := rfl
  have hBridge11 : q11EdgeS003G010082F03AtanArgument = q11EdgeS003G010082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G010082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G010082F03AtanMagnitude = q11EdgeS003G010082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G010082F03AtanMagnitude = N3.frac (1857565689053734022709) (76029228012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt5 : (1 : Int) * 76029228012500000000 < (1857565689053734022709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1781536461041234022708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G010082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1857565689053734022709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1857565689053734022709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 76029228012500000000 * (1857565689053734022709 : Int) = (76029228012500000000 : Int) * 1 * (1857565689053734022709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G010082F03AtanMagnitude) = N3.frac (76029228012500000000) (1857565689053734022709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G010082F03AtanReduced = N3.frac (76029228012500000000) (1857565689053734022709) := rfl
  have hInt14 : (1857565689053734022709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1857565689053734022709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (76029228012500000000 : Int) * 1857565689053734022709 = (76029228012500000000 : Int) * 1857565689053734022709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G010082F03AtanMagnitude) = q11EdgeS003G010082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G010082F03AtanIndex_exact : atIdx q11EdgeS003G010082F03AtanReduced = q11EdgeS003G010082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G010082F03AtanReduced = N3.frac (76029228012500000000) (1857565689053734022709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1857565689053734022709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1857565689053734022708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (76029228012500000000 : Int) * 8 < (1 : Int) * 1857565689053734022709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1249331864953734022708 rfl
  have hBridge13 : q11EdgeS003G010082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G010082F03AtanIndex]
theorem q11EdgeS003G010082F03AtanRatio_exact : (q11EdgeS003G010082F03AtanReduced - (q11EdgeS003G010082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G010082F03AtanReduced * ((q11EdgeS003G010082F03AtanIndex : Rat) / 4)) = q11EdgeS003G010082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G010082F03AtanReduced = N3.frac (76029228012500000000) (1857565689053734022709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G010082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G010082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G010082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G010082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1857565689053734022709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1857565689053734022709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((76029228012500000000 : Int) * 1 - (0 : Int) * 1857565689053734022709) * (1857565689053734022709 : Int) = (76029228012500000000 : Int) * 1857565689053734022709 * 1 := rfl
  have hBridge16 : (q11EdgeS003G010082F03AtanReduced - ((q11EdgeS003G010082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (76029228012500000000) (1857565689053734022709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1857565689053734022709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76029228012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1857565689053734022709 * 1 := rfl
  have hBridge22 : (q11EdgeS003G010082F03AtanReduced * ((q11EdgeS003G010082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G010082F03AtanReduced * ((q11EdgeS003G010082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1857565689053734022709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1857565689053734022709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (76029228012500000000 : Int) * 1 * (1857565689053734022709 : Int) = (76029228012500000000 : Int) * 1857565689053734022709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082F03AtanReduced - ((q11EdgeS003G010082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082F03AtanReduced * ((q11EdgeS003G010082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (76029228012500000000) (1857565689053734022709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G010082F03AtanRatio = N3.frac (76029228012500000000) (1857565689053734022709) := rfl
  have hInt35 : (1857565689053734022709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1857565689053734022709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (76029228012500000000 : Int) * 1857565689053734022709 = (76029228012500000000 : Int) * 1857565689053734022709 := rfl
  have hBridge38 : ((q11EdgeS003G010082F03AtanReduced - ((q11EdgeS003G010082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082F03AtanReduced * ((q11EdgeS003G010082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G010082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G010082F03AtanDown_exact : rdn q11EdgeS003G010082F03AtanRatio = q11EdgeS003G010082F03AtanDown := by
  have hBridge1 : q11EdgeS003G010082F03AtanRatio = N3.frac (76029228012500000000) (1857565689053734022709) := rfl
  have hInt2 : 0 < (1857565689053734022709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (45002457109 : Int) * 1857565689053734022709 ≤ (76029228012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1785836121944195511719 rfl
  have hInt4 : (76029228012500000000 : Int) * 1099511627776 < ((45002457109 : Int)+1) * 1857565689053734022709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71729567109538510989 rfl
  have hBridge5 : (rdn q11EdgeS003G010082F03AtanRatio) = N3.frac (45002457109) 1099511627776 := root129_rdn_cert (45002457109 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082F03AtanDown = N3.frac (45002457109) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45002457109 : Int) * 1099511627776 = (45002457109 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G010082F03AtanRatio) = q11EdgeS003G010082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G010082F03AtanUp_exact : rup q11EdgeS003G010082F03AtanRatio = q11EdgeS003G010082F03AtanUp := by
  have hBridge1 : q11EdgeS003G010082F03AtanRatio = N3.frac (76029228012500000000) (1857565689053734022709) := rfl
  have hInt2 : 0 < (1857565689053734022709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((45002457110 : Int)-1) * 1857565689053734022709 < (76029228012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1785836121944195511718 rfl
  have hInt4 : (76029228012500000000 : Int) * 1099511627776 ≤ (45002457110 : Int) * 1857565689053734022709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71729567109538510990 rfl
  have hBridge5 : (rup q11EdgeS003G010082F03AtanRatio) = N3.frac (45002457110) 1099511627776 := root129_rup_cert (45002457110 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082F03AtanUp = N3.frac (22501228555) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45002457110 : Int) * 549755813888 = (22501228555 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G010082F03AtanRatio) = q11EdgeS003G010082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G010082F03AtanH0 : Rat := ((8942504491314395453592669407894489081925649265993907072723855537207436513116373981700562707265609152903390438009608425065533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G010082F03AtanH1 : Rat := ((2464588258411826593984358663920557301596295416216144602745452441187161986048623337805679679936089947 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G010082F03AtanH2 : Rat := ((1222961789581864230774797171928294602233489067080540716189983951037342780493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G010082F03AtanH3 : Rat := ((144500398147272211957826773861660884534644094989455 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G010082F03AtanH4 : Rat := ((13279957025448294460027007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G010082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082F03AtanP1 : Rat := ((2025221145847384637881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G010082F03AtanP2 : Rat := ((4101520689587393598887599112006713500170161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G010082F03AtanP3 : Rat := ((8306486430682936466212257132015205100450877233836950910866468841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G010082F03AtanP4 : Rat := ((16822471967113448718192341526881253132441329793597213301637494576078598751775954765921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G010082F03AtanP5 : Rat := ((34069225953223005274071979720211980689581415882832855172176988206275994139749734902774300634508002704453401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G010082F03AtanP6 : Rat := ((68997716823119749878754936950392524868412569598150653562757033102290280095333639158898140026145671234221805776673958872423883281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G010082F03AtanH6_exact : hsum (-q11EdgeS003G010082F03AtanDown ^ 2) 6 0 = q11EdgeS003G010082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G010082F03AtanDown = N3.frac (45002457109) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45002457109 : Int) * (45002457109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2025221145847384637881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F03AtanDown ^ 2) = (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) := pow_two q11EdgeS003G010082F03AtanDown
  have hBridge8 : (q11EdgeS003G010082F03AtanDown ^ 2) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F03AtanDown ^ 2)) = N3.frac (-2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G010082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G010082F03AtanH5_exact : hsum (-q11EdgeS003G010082F03AtanDown ^ 2) 5 1 = q11EdgeS003G010082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G010082F03AtanDown = N3.frac (45002457109) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45002457109 : Int) * (45002457109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2025221145847384637881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F03AtanDown ^ 2) = (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) := pow_two q11EdgeS003G010082F03AtanDown
  have hBridge8 : (q11EdgeS003G010082F03AtanDown ^ 2) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F03AtanDown ^ 2)) = N3.frac (-2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2025221145847384637881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F03AtanDown ^ 2)) * q11EdgeS003G010082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082F03AtanDown ^ 2)) * q11EdgeS003G010082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082F03AtanDown ^ 2)) * q11EdgeS003G010082F03AtanH6)) = q11EdgeS003G010082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F03AtanDown ^ 2) 5 0 q11EdgeS003G010082F03AtanH6 q11EdgeS003G010082F03AtanH5 q11EdgeS003G010082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9715ed1e32f10d8a : q11EdgeS003G010082F03AtanH4 = N3.frac (13279957025448294460027007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G010082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F03AtanH4_exact : hsum (-q11EdgeS003G010082F03AtanDown ^ 2) 4 2 = q11EdgeS003G010082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G010082F03AtanDown = N3.frac (45002457109) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45002457109 : Int) * (45002457109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2025221145847384637881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F03AtanDown ^ 2) = (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) := pow_two q11EdgeS003G010082F03AtanDown
  have hBridge8 : (q11EdgeS003G010082F03AtanDown ^ 2) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F03AtanDown ^ 2)) = N3.frac (-2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F03AtanH4 = N3.frac (13279957025448294460027007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9715ed1e32f10d8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2025221145847384637881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2025221145847384637881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F03AtanDown ^ 2)) * q11EdgeS003G010082F03AtanH5) = N3.frac (-2025221145847384637881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2025221145847384637881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13279957025448294460027007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082F03AtanDown ^ 2)) * q11EdgeS003G010082F03AtanH5)) = N3.frac (13279957025448294460027007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13279957025448294460027007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13279957025448294460027007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082F03AtanDown ^ 2)) * q11EdgeS003G010082F03AtanH5)) = q11EdgeS003G010082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F03AtanDown ^ 2) 4 1 q11EdgeS003G010082F03AtanH5 q11EdgeS003G010082F03AtanH4 q11EdgeS003G010082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5f98c7823991516c : q11EdgeS003G010082F03AtanH3 = N3.frac (144500398147272211957826773861660884534644094989455) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G010082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F03AtanH3_exact : hsum (-q11EdgeS003G010082F03AtanDown ^ 2) 3 3 = q11EdgeS003G010082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G010082F03AtanDown = N3.frac (45002457109) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45002457109 : Int) * (45002457109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2025221145847384637881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F03AtanDown ^ 2) = (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) := pow_two q11EdgeS003G010082F03AtanDown
  have hBridge8 : (q11EdgeS003G010082F03AtanDown ^ 2) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F03AtanDown ^ 2)) = N3.frac (-2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F03AtanH3 = N3.frac (144500398147272211957826773861660884534644094989455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f98c7823991516c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F03AtanH4 = N3.frac (13279957025448294460027007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9715ed1e32f10d8a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2025221145847384637881 : Int) * (13279957025448294460027007 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-26894849783882420619717796750162058756175252167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F03AtanDown ^ 2)) * q11EdgeS003G010082F03AtanH4) = N3.frac (-26894849783882420619717796750162058756175252167) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-26894849783882420619717796750162058756175252167 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144500398147272211957826773861660884534644094989455 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082F03AtanDown ^ 2)) * q11EdgeS003G010082F03AtanH4)) = N3.frac (144500398147272211957826773861660884534644094989455) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144500398147272211957826773861660884534644094989455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144500398147272211957826773861660884534644094989455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082F03AtanDown ^ 2)) * q11EdgeS003G010082F03AtanH4)) = q11EdgeS003G010082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F03AtanDown ^ 2) 3 2 q11EdgeS003G010082F03AtanH4 q11EdgeS003G010082F03AtanH3 q11EdgeS003G010082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d167d665d4dddd29 : q11EdgeS003G010082F03AtanH2 = N3.frac (1222961789581864230774797171928294602233489067080540716189983951037342780493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G010082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F03AtanH2_exact : hsum (-q11EdgeS003G010082F03AtanDown ^ 2) 2 4 = q11EdgeS003G010082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G010082F03AtanDown = N3.frac (45002457109) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45002457109 : Int) * (45002457109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2025221145847384637881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F03AtanDown ^ 2) = (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) := pow_two q11EdgeS003G010082F03AtanDown
  have hBridge8 : (q11EdgeS003G010082F03AtanDown ^ 2) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F03AtanDown ^ 2)) = N3.frac (-2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F03AtanH2 = N3.frac (1222961789581864230774797171928294602233489067080540716189983951037342780493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d167d665d4dddd29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F03AtanH3 = N3.frac (144500398147272211957826773861660884534644094989455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f98c7823991516c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2025221145847384637881 : Int) * (144500398147272211957826773861660884534644094989455 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-292645261911221925285599217309585846991454690852644357657829291688544855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F03AtanDown ^ 2)) * q11EdgeS003G010082F03AtanH3) = N3.frac (-292645261911221925285599217309585846991454690852644357657829291688544855) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-292645261911221925285599217309585846991454690852644357657829291688544855 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222961789581864230774797171928294602233489067080540716189983951037342780493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082F03AtanDown ^ 2)) * q11EdgeS003G010082F03AtanH3)) = N3.frac (1222961789581864230774797171928294602233489067080540716189983951037342780493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222961789581864230774797171928294602233489067080540716189983951037342780493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222961789581864230774797171928294602233489067080540716189983951037342780493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082F03AtanDown ^ 2)) * q11EdgeS003G010082F03AtanH3)) = q11EdgeS003G010082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F03AtanDown ^ 2) 2 3 q11EdgeS003G010082F03AtanH3 q11EdgeS003G010082F03AtanH2 q11EdgeS003G010082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_50fc1f4e2c3e4a71 : q11EdgeS003G010082F03AtanH1 = N3.frac (2464588258411826593984358663920557301596295416216144602745452441187161986048623337805679679936089947) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G010082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F03AtanH1_exact : hsum (-q11EdgeS003G010082F03AtanDown ^ 2) 1 5 = q11EdgeS003G010082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G010082F03AtanDown = N3.frac (45002457109) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45002457109 : Int) * (45002457109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2025221145847384637881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F03AtanDown ^ 2) = (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) := pow_two q11EdgeS003G010082F03AtanDown
  have hBridge8 : (q11EdgeS003G010082F03AtanDown ^ 2) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F03AtanDown ^ 2)) = N3.frac (-2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F03AtanH1 = N3.frac (2464588258411826593984358663920557301596295416216144602745452441187161986048623337805679679936089947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50fc1f4e2c3e4a71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F03AtanH2 = N3.frac (1222961789581864230774797171928294602233489067080540716189983951037342780493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d167d665d4dddd29
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2025221145847384637881 : Int) * (1222961789581864230774797171928294602233489067080540716189983951037342780493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2476768076824551181891406705275390769828307105789346543380615847501797228016497470841530475655333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F03AtanDown ^ 2)) * q11EdgeS003G010082F03AtanH2) = N3.frac (-2476768076824551181891406705275390769828307105789346543380615847501797228016497470841530475655333) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2476768076824551181891406705275390769828307105789346543380615847501797228016497470841530475655333 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464588258411826593984358663920557301596295416216144602745452441187161986048623337805679679936089947 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082F03AtanDown ^ 2)) * q11EdgeS003G010082F03AtanH2)) = N3.frac (2464588258411826593984358663920557301596295416216144602745452441187161986048623337805679679936089947) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464588258411826593984358663920557301596295416216144602745452441187161986048623337805679679936089947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464588258411826593984358663920557301596295416216144602745452441187161986048623337805679679936089947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082F03AtanDown ^ 2)) * q11EdgeS003G010082F03AtanH2)) = q11EdgeS003G010082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F03AtanDown ^ 2) 1 4 q11EdgeS003G010082F03AtanH2 q11EdgeS003G010082F03AtanH1 q11EdgeS003G010082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_561809c76cc44969 : q11EdgeS003G010082F03AtanH0 = N3.frac (8942504491314395453592669407894489081925649265993907072723855537207436513116373981700562707265609152903390438009608425065533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G010082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F03AtanH0_exact : hsum (-q11EdgeS003G010082F03AtanDown ^ 2) 0 6 = q11EdgeS003G010082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G010082F03AtanDown = N3.frac (45002457109) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45002457109 : Int) * (45002457109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2025221145847384637881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F03AtanDown ^ 2) = (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) := pow_two q11EdgeS003G010082F03AtanDown
  have hBridge8 : (q11EdgeS003G010082F03AtanDown ^ 2) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F03AtanDown ^ 2)) = N3.frac (-2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F03AtanH0 = N3.frac (8942504491314395453592669407894489081925649265993907072723855537207436513116373981700562707265609152903390438009608425065533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_561809c76cc44969
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F03AtanH1 = N3.frac (2464588258411826593984358663920557301596295416216144602745452441187161986048623337805679679936089947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50fc1f4e2c3e4a71
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2025221145847384637881 : Int) * (2464588258411826593984358663920557301596295416216144602745452441187161986048623337805679679936089947 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4991336256742809565090523095947062626781306159352399234379133205907497171980757691158441850068433022014052875961639482307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F03AtanDown ^ 2)) * q11EdgeS003G010082F03AtanH1) = N3.frac (-4991336256742809565090523095947062626781306159352399234379133205907497171980757691158441850068433022014052875961639482307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4991336256742809565090523095947062626781306159352399234379133205907497171980757691158441850068433022014052875961639482307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942504491314395453592669407894489081925649265993907072723855537207436513116373981700562707265609152903390438009608425065533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082F03AtanDown ^ 2)) * q11EdgeS003G010082F03AtanH1)) = N3.frac (8942504491314395453592669407894489081925649265993907072723855537207436513116373981700562707265609152903390438009608425065533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942504491314395453592669407894489081925649265993907072723855537207436513116373981700562707265609152903390438009608425065533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942504491314395453592669407894489081925649265993907072723855537207436513116373981700562707265609152903390438009608425065533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082F03AtanDown ^ 2)) * q11EdgeS003G010082F03AtanH1)) = q11EdgeS003G010082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F03AtanDown ^ 2) 0 5 q11EdgeS003G010082F03AtanH1 q11EdgeS003G010082F03AtanH0 q11EdgeS003G010082F03AtanH1_exact hBridge33
theorem q11EdgeS003G010082F03AtanP0_exact : (q11EdgeS003G010082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G010082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G010082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5e1c35267021961e : q11EdgeS003G010082F03AtanP1 = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G010082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F03AtanP1_exact : (q11EdgeS003G010082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G010082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G010082F03AtanP1 = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5e1c35267021961e
  have hBridge2 : q11EdgeS003G010082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082F03AtanDown = N3.frac (45002457109) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45002457109 : Int) * (45002457109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2025221145847384637881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F03AtanDown ^ 2) = (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) := pow_two q11EdgeS003G010082F03AtanDown
  have hBridge10 : (q11EdgeS003G010082F03AtanDown ^ 2) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2025221145847384637881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2025221145847384637881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F03AtanP0 * (q11EdgeS003G010082F03AtanDown ^ 2)) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2025221145847384637881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2025221145847384637881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F03AtanP0 * (q11EdgeS003G010082F03AtanDown ^ 2)) = q11EdgeS003G010082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F03AtanDown ^ 2) 0 q11EdgeS003G010082F03AtanP0 q11EdgeS003G010082F03AtanP1 q11EdgeS003G010082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fa1e905cfbe9397a : q11EdgeS003G010082F03AtanP2 = N3.frac (4101520689587393598887599112006713500170161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G010082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F03AtanP2_exact : (q11EdgeS003G010082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G010082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G010082F03AtanP2 = N3.frac (4101520689587393598887599112006713500170161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa1e905cfbe9397a
  have hBridge2 : q11EdgeS003G010082F03AtanP1 = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5e1c35267021961e
  have hBridge3 : q11EdgeS003G010082F03AtanDown = N3.frac (45002457109) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45002457109 : Int) * (45002457109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2025221145847384637881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F03AtanDown ^ 2) = (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) := pow_two q11EdgeS003G010082F03AtanDown
  have hBridge10 : (q11EdgeS003G010082F03AtanDown ^ 2) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2025221145847384637881 : Int) * (2025221145847384637881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4101520689587393598887599112006713500170161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F03AtanP1 * (q11EdgeS003G010082F03AtanDown ^ 2)) = N3.frac (4101520689587393598887599112006713500170161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4101520689587393598887599112006713500170161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4101520689587393598887599112006713500170161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F03AtanP1 * (q11EdgeS003G010082F03AtanDown ^ 2)) = q11EdgeS003G010082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F03AtanDown ^ 2) 1 q11EdgeS003G010082F03AtanP1 q11EdgeS003G010082F03AtanP2 q11EdgeS003G010082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4184797fa48409e5 : q11EdgeS003G010082F03AtanP3 = N3.frac (8306486430682936466212257132015205100450877233836950910866468841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G010082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F03AtanP3_exact : (q11EdgeS003G010082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G010082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G010082F03AtanP3 = N3.frac (8306486430682936466212257132015205100450877233836950910866468841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4184797fa48409e5
  have hBridge2 : q11EdgeS003G010082F03AtanP2 = N3.frac (4101520689587393598887599112006713500170161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa1e905cfbe9397a
  have hBridge3 : q11EdgeS003G010082F03AtanDown = N3.frac (45002457109) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45002457109 : Int) * (45002457109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2025221145847384637881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F03AtanDown ^ 2) = (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) := pow_two q11EdgeS003G010082F03AtanDown
  have hBridge10 : (q11EdgeS003G010082F03AtanDown ^ 2) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4101520689587393598887599112006713500170161 : Int) * (2025221145847384637881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8306486430682936466212257132015205100450877233836950910866468841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F03AtanP2 * (q11EdgeS003G010082F03AtanDown ^ 2)) = N3.frac (8306486430682936466212257132015205100450877233836950910866468841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8306486430682936466212257132015205100450877233836950910866468841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8306486430682936466212257132015205100450877233836950910866468841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F03AtanP2 * (q11EdgeS003G010082F03AtanDown ^ 2)) = q11EdgeS003G010082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F03AtanDown ^ 2) 2 q11EdgeS003G010082F03AtanP2 q11EdgeS003G010082F03AtanP3 q11EdgeS003G010082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_05820e798d3bd8a0 : q11EdgeS003G010082F03AtanP4 = N3.frac (16822471967113448718192341526881253132441329793597213301637494576078598751775954765921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G010082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F03AtanP4_exact : (q11EdgeS003G010082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G010082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G010082F03AtanP4 = N3.frac (16822471967113448718192341526881253132441329793597213301637494576078598751775954765921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_05820e798d3bd8a0
  have hBridge2 : q11EdgeS003G010082F03AtanP3 = N3.frac (8306486430682936466212257132015205100450877233836950910866468841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4184797fa48409e5
  have hBridge3 : q11EdgeS003G010082F03AtanDown = N3.frac (45002457109) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45002457109 : Int) * (45002457109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2025221145847384637881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F03AtanDown ^ 2) = (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) := pow_two q11EdgeS003G010082F03AtanDown
  have hBridge10 : (q11EdgeS003G010082F03AtanDown ^ 2) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8306486430682936466212257132015205100450877233836950910866468841 : Int) * (2025221145847384637881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (16822471967113448718192341526881253132441329793597213301637494576078598751775954765921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F03AtanP3 * (q11EdgeS003G010082F03AtanDown ^ 2)) = N3.frac (16822471967113448718192341526881253132441329793597213301637494576078598751775954765921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16822471967113448718192341526881253132441329793597213301637494576078598751775954765921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (16822471967113448718192341526881253132441329793597213301637494576078598751775954765921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F03AtanP3 * (q11EdgeS003G010082F03AtanDown ^ 2)) = q11EdgeS003G010082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F03AtanDown ^ 2) 3 q11EdgeS003G010082F03AtanP3 q11EdgeS003G010082F03AtanP4 q11EdgeS003G010082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_04825a095ecefddb : q11EdgeS003G010082F03AtanP5 = N3.frac (34069225953223005274071979720211980689581415882832855172176988206275994139749734902774300634508002704453401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G010082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F03AtanP5_exact : (q11EdgeS003G010082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G010082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G010082F03AtanP5 = N3.frac (34069225953223005274071979720211980689581415882832855172176988206275994139749734902774300634508002704453401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_04825a095ecefddb
  have hBridge2 : q11EdgeS003G010082F03AtanP4 = N3.frac (16822471967113448718192341526881253132441329793597213301637494576078598751775954765921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_05820e798d3bd8a0
  have hBridge3 : q11EdgeS003G010082F03AtanDown = N3.frac (45002457109) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45002457109 : Int) * (45002457109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2025221145847384637881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F03AtanDown ^ 2) = (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) := pow_two q11EdgeS003G010082F03AtanDown
  have hBridge10 : (q11EdgeS003G010082F03AtanDown ^ 2) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16822471967113448718192341526881253132441329793597213301637494576078598751775954765921 : Int) * (2025221145847384637881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (34069225953223005274071979720211980689581415882832855172176988206275994139749734902774300634508002704453401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F03AtanP4 * (q11EdgeS003G010082F03AtanDown ^ 2)) = N3.frac (34069225953223005274071979720211980689581415882832855172176988206275994139749734902774300634508002704453401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34069225953223005274071979720211980689581415882832855172176988206275994139749734902774300634508002704453401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (34069225953223005274071979720211980689581415882832855172176988206275994139749734902774300634508002704453401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F03AtanP4 * (q11EdgeS003G010082F03AtanDown ^ 2)) = q11EdgeS003G010082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F03AtanDown ^ 2) 4 q11EdgeS003G010082F03AtanP4 q11EdgeS003G010082F03AtanP5 q11EdgeS003G010082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1796361fd165214c : q11EdgeS003G010082F03AtanP6 = N3.frac (68997716823119749878754936950392524868412569598150653562757033102290280095333639158898140026145671234221805776673958872423883281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G010082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F03AtanP6_exact : (q11EdgeS003G010082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G010082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G010082F03AtanP6 = N3.frac (68997716823119749878754936950392524868412569598150653562757033102290280095333639158898140026145671234221805776673958872423883281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1796361fd165214c
  have hBridge2 : q11EdgeS003G010082F03AtanP5 = N3.frac (34069225953223005274071979720211980689581415882832855172176988206275994139749734902774300634508002704453401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_04825a095ecefddb
  have hBridge3 : q11EdgeS003G010082F03AtanDown = N3.frac (45002457109) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45002457109 : Int) * (45002457109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2025221145847384637881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F03AtanDown ^ 2) = (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanDown) := pow_two q11EdgeS003G010082F03AtanDown
  have hBridge10 : (q11EdgeS003G010082F03AtanDown ^ 2) = N3.frac (2025221145847384637881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34069225953223005274071979720211980689581415882832855172176988206275994139749734902774300634508002704453401 : Int) * (2025221145847384637881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (68997716823119749878754936950392524868412569598150653562757033102290280095333639158898140026145671234221805776673958872423883281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F03AtanP5 * (q11EdgeS003G010082F03AtanDown ^ 2)) = N3.frac (68997716823119749878754936950392524868412569598150653562757033102290280095333639158898140026145671234221805776673958872423883281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68997716823119749878754936950392524868412569598150653562757033102290280095333639158898140026145671234221805776673958872423883281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (68997716823119749878754936950392524868412569598150653562757033102290280095333639158898140026145671234221805776673958872423883281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F03AtanP5 * (q11EdgeS003G010082F03AtanDown ^ 2)) = q11EdgeS003G010082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F03AtanDown ^ 2) 5 q11EdgeS003G010082F03AtanP5 q11EdgeS003G010082F03AtanP6 q11EdgeS003G010082F03AtanP5_exact hBridge19
def q11EdgeS003G010082F03AtanSeries : QI := ⟨((6324677698234887385131093324172079391133576979944651669879201145089911282037254378032878535206398561658557492151839945749174870903076641423206164520763914110451 : Rat) / (45045 * 2 ^ 520)), ((6324677698375506570098190062457687222931685769181126580672865819123119425344138802287221847393608044212903416822356538408826250910479084643736370159928888867341 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G010082F03AtanShifted : QI := ⟨((6324677698234887385131093324172079391133576979944651669879201145089911282037254378032878535206398561658557492151839945749174870903076641423206164520763914110451 : Rat) / (45045 * 2 ^ 520)), ((6324677698375506570098190062457687222931685769181126580672865819123119425344138802287221847393608044212903416822356538408826250910479084643736370159928888867341 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G010082F03AtanPositive : QI := ⟨((4511640942082337068907454785477985254302991555287050469264307529270315983301537292453193551154326682100525531352098303314860894153376795427174684103060770947163532866106936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4511640942085019167024141773636918247587722620903143691014059935519755148869361054212987315152884307388992894179485247966121883549929369229097207706743919623239153379277812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G010082F03AtanValue : QI := ⟨((1682131473567 : Rat) / 1099511627776), ((1682131473569 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_441e1aa3bbfd7ab3 : q11EdgeS003G010082F03AtanSeries.lo = N3.frac (6324677698234887385131093324172079391133576979944651669879201145089911282037254378032878535206398561658557492151839945749174870903076641423206164520763914110451) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7e7926bb9fc5916 : q11EdgeS003G010082F03AtanSeries.hi = N3.frac (6324677698375506570098190062457687222931685769181126580672865819123119425344138802287221847393608044212903416822356538408826250910479084643736370159928888867341) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F03AtanSeries_exact : atser q11EdgeS003G010082F03AtanRatio = q11EdgeS003G010082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G010082F03AtanRatio q11EdgeS003G010082F03AtanDown q11EdgeS003G010082F03AtanUp q11EdgeS003G010082F03AtanH0 q11EdgeS003G010082F03AtanP6 q11EdgeS003G010082F03AtanSeries
    q11EdgeS003G010082F03AtanDown_exact q11EdgeS003G010082F03AtanUp_exact q11EdgeS003G010082F03AtanH0_exact q11EdgeS003G010082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F03AtanDown = N3.frac (45002457109) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G010082F03AtanUp = N3.frac (22501228555) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G010082F03AtanH0 = N3.frac (8942504491314395453592669407894489081925649265993907072723855537207436513116373981700562707265609152903390438009608425065533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_561809c76cc44969
  have hBridge7 : q11EdgeS003G010082F03AtanP6 = N3.frac (68997716823119749878754936950392524868412569598150653562757033102290280095333639158898140026145671234221805776673958872423883281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1796361fd165214c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (45002457109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45002457109 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G010082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (45002457109 : Int) * (8942504491314395453592669407894489081925649265993907072723855537207436513116373981700562707265609152903390438009608425065533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (402434674817415944434568704985588170906827818219868135295587052614289815317360136037083124114885498574292651007208126478896689346724097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanH0) = N3.frac (402434674817415944434568704985588170906827818219868135295587052614289815317360136037083124114885498574292651007208126478896689346724097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (45002457109 : Int) * (68997716823119749878754936950392524868412569598150653562757033102290280095333639158898140026145671234221805776673958872423883281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3105066791951374283489477000432038861104952532257252152678291421973911539657848527293196382226496708304081907457298266833485810220424694629 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanP6) = N3.frac (3105066791951374283489477000432038861104952532257252152678291421973911539657848527293196382226496708304081907457298266833485810220424694629) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3105066791951374283489477000432038861104952532257252152678291421973911539657848527293196382226496708304081907457298266833485810220424694629 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3105066791951374283489477000432038861104952532257252152678291421973911539657848527293196382226496708304081907457298266833485810220424694629 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanP6) / (13 : Rat)) = N3.frac (3105066791951374283489477000432038861104952532257252152678291421973911539657848527293196382226496708304081907457298266833485810220424694629) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((402434674817415944434568704985588170906827818219868135295587052614289815317360136037083124114885498574292651007208126478896689346724097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3105066791951374283489477000432038861104952532257252152678291421973911539657848527293196382226496708304081907457298266833485810220424694629 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6324677698234887385131093324172079391133576979944651669879201145089911282037254378032878535206398561658557492151839945749174870903076641423206164520763914110451 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanH0) - ((q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanP6) / (13 : Rat))) = N3.frac (6324677698234887385131093324172079391133576979944651669879201145089911282037254378032878535206398561658557492151839945749174870903076641423206164520763914110451) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((402434674817415944434568704985588170906827818219868135295587052614289815317360136037083124114885498574292651007208126478896689346724097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3105066791951374283489477000432038861104952532257252152678291421973911539657848527293196382226496708304081907457298266833485810220424694629 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6324677698234887406649206192395103175715652592938680977336522193632668700097813932312085505035288855800408420981462134296462489582153630579262829348307047889421 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanH0) + ((q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanP6) / (13 : Rat))) = N3.frac (6324677698234887406649206192395103175715652592938680977336522193632668700097813932312085505035288855800408420981462134296462489582153630579262829348307047889421) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22501228555 : Int) * 1099511627776 - (45002457109 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G010082F03AtanUp - q11EdgeS003G010082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6324677698234887406649206192395103175715652592938680977336522193632668700097813932312085505035288855800408420981462134296462489582153630579262829348307047889421 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6324677698375506570098190062457687222931685769181126580672865819123119425344138802287221847393608044212903416822356538408826250910479084643736370159928888867341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanH0) + ((q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G010082F03AtanUp - q11EdgeS003G010082F03AtanDown)) = N3.frac (6324677698375506570098190062457687222931685769181126580672865819123119425344138802287221847393608044212903416822356538408826250910479084643736370159928888867341) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G010082F03AtanSeries.lo = N3.frac (6324677698234887385131093324172079391133576979944651669879201145089911282037254378032878535206398561658557492151839945749174870903076641423206164520763914110451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_441e1aa3bbfd7ab3
  have hBridge52 : q11EdgeS003G010082F03AtanSeries.hi = N3.frac (6324677698375506570098190062457687222931685769181126580672865819123119425344138802287221847393608044212903416822356538408826250910479084643736370159928888867341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7e7926bb9fc5916
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6324677698234887385131093324172079391133576979944651669879201145089911282037254378032878535206398561658557492151839945749174870903076641423206164520763914110451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6324677698234887385131093324172079391133576979944651669879201145089911282037254378032878535206398561658557492151839945749174870903076641423206164520763914110451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanH0) - ((q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanP6) / (13 : Rat))) = q11EdgeS003G010082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6324677698375506570098190062457687222931685769181126580672865819123119425344138802287221847393608044212903416822356538408826250910479084643736370159928888867341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6324677698375506570098190062457687222931685769181126580672865819123119425344138802287221847393608044212903416822356538408826250910479084643736370159928888867341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanH0) + ((q11EdgeS003G010082F03AtanDown * q11EdgeS003G010082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G010082F03AtanUp - q11EdgeS003G010082F03AtanDown)) = q11EdgeS003G010082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2fb3d3b5b2c9d6c1 : q11EdgeS003G010082F03AtanShifted.lo = N3.frac (6324677698234887385131093324172079391133576979944651669879201145089911282037254378032878535206398561658557492151839945749174870903076641423206164520763914110451) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0b52c32b581ba61 : q11EdgeS003G010082F03AtanShifted.hi = N3.frac (6324677698375506570098190062457687222931685769181126580672865819123119425344138802287221847393608044212903416822356538408826250910479084643736370159928888867341) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F03AtanShifted_exact : atanS q11EdgeS003G010082F03AtanReduced = q11EdgeS003G010082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G010082F03AtanReduced q11EdgeS003G010082F03AtanRatio q11EdgeS003G010082F03AtanIndex q11EdgeS003G010082F03AtanSeries q11EdgeS003G010082F03AtanShifted
    q11EdgeS003G010082F03AtanIndex_exact q11EdgeS003G010082F03AtanRatio_exact q11EdgeS003G010082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F03AtanSeries.lo = N3.frac (6324677698234887385131093324172079391133576979944651669879201145089911282037254378032878535206398561658557492151839945749174870903076641423206164520763914110451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_441e1aa3bbfd7ab3
  have hBridge5 : q11EdgeS003G010082F03AtanSeries.hi = N3.frac (6324677698375506570098190062457687222931685769181126580672865819123119425344138802287221847393608044212903416822356538408826250910479084643736370159928888867341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7e7926bb9fc5916
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6324677698234887385131093324172079391133576979944651669879201145089911282037254378032878535206398561658557492151839945749174870903076641423206164520763914110451 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6324677698234887385131093324172079391133576979944651669879201145089911282037254378032878535206398561658557492151839945749174870903076641423206164520763914110451 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G010082F03AtanSeries.lo) = N3.frac (6324677698234887385131093324172079391133576979944651669879201145089911282037254378032878535206398561658557492151839945749174870903076641423206164520763914110451) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6324677698375506570098190062457687222931685769181126580672865819123119425344138802287221847393608044212903416822356538408826250910479084643736370159928888867341 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6324677698375506570098190062457687222931685769181126580672865819123119425344138802287221847393608044212903416822356538408826250910479084643736370159928888867341 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G010082F03AtanSeries.hi) = N3.frac (6324677698375506570098190062457687222931685769181126580672865819123119425344138802287221847393608044212903416822356538408826250910479084643736370159928888867341) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G010082F03AtanShifted.lo = N3.frac (6324677698234887385131093324172079391133576979944651669879201145089911282037254378032878535206398561658557492151839945749174870903076641423206164520763914110451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fb3d3b5b2c9d6c1
  have hBridge17 : q11EdgeS003G010082F03AtanShifted.hi = N3.frac (6324677698375506570098190062457687222931685769181126580672865819123119425344138802287221847393608044212903416822356538408826250910479084643736370159928888867341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0b52c32b581ba61
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6324677698234887385131093324172079391133576979944651669879201145089911282037254378032878535206398561658557492151839945749174870903076641423206164520763914110451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6324677698234887385131093324172079391133576979944651669879201145089911282037254378032878535206398561658557492151839945749174870903076641423206164520763914110451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G010082F03AtanSeries.lo) = q11EdgeS003G010082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6324677698375506570098190062457687222931685769181126580672865819123119425344138802287221847393608044212903416822356538408826250910479084643736370159928888867341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6324677698375506570098190062457687222931685769181126580672865819123119425344138802287221847393608044212903416822356538408826250910479084643736370159928888867341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G010082F03AtanSeries.hi) = q11EdgeS003G010082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G010082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c996aab790a39885 : q11EdgeS003G010082F03AtanPositive.lo = N3.frac (4511640942082337068907454785477985254302991555287050469264307529270315983301537292453193551154326682100525531352098303314860894153376795427174684103060770947163532866106936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6ffee8cb1813e26 : q11EdgeS003G010082F03AtanPositive.hi = N3.frac (4511640942085019167024141773636918247587722620903143691014059935519755148869361054212987315152884307388992894179485247966121883549929369229097207706743919623239153379277812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F03AtanPositive_exact : atanP q11EdgeS003G010082F03AtanMagnitude = q11EdgeS003G010082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G010082F03AtanMagnitude q11EdgeS003G010082F03AtanReduced q11EdgeS003G010082F03AtanShifted q11EdgeS003G010082F03AtanPositive
    q11EdgeS003G010082F03AtanReduced_exact q11EdgeS003G010082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F03AtanMagnitude = N3.frac (1857565689053734022709) (76029228012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt7 : (1 : Int) * 76029228012500000000 < (1857565689053734022709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1781536461041234022708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G010082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G010082F03AtanShifted.lo = N3.frac (6324677698234887385131093324172079391133576979944651669879201145089911282037254378032878535206398561658557492151839945749174870903076641423206164520763914110451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fb3d3b5b2c9d6c1
  have hBridge24 : q11EdgeS003G010082F03AtanShifted.hi = N3.frac (6324677698375506570098190062457687222931685769181126580672865819123119425344138802287221847393608044212903416822356538408826250910479084643736370159928888867341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0b52c32b581ba61
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6324677698375506570098190062457687222931685769181126580672865819123119425344138802287221847393608044212903416822356538408826250910479084643736370159928888867341 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4511640942082337068907454785477985254302991555287050469264307529270315983301537292453193551154326682100525531352098303314860894153376795427174684103060770947163532866106936807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082F03AtanShifted.hi) = N3.frac (4511640942082337068907454785477985254302991555287050469264307529270315983301537292453193551154326682100525531352098303314860894153376795427174684103060770947163532866106936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6324677698234887385131093324172079391133576979944651669879201145089911282037254378032878535206398561658557492151839945749174870903076641423206164520763914110451 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4511640942085019167024141773636918247587722620903143691014059935519755148869361054212987315152884307388992894179485247966121883549929369229097207706743919623239153379277812249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082F03AtanShifted.lo) = N3.frac (4511640942085019167024141773636918247587722620903143691014059935519755148869361054212987315152884307388992894179485247966121883549929369229097207706743919623239153379277812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G010082F03AtanPositive.lo = N3.frac (4511640942082337068907454785477985254302991555287050469264307529270315983301537292453193551154326682100525531352098303314860894153376795427174684103060770947163532866106936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c996aab790a39885
  have hBridge46 : q11EdgeS003G010082F03AtanPositive.hi = N3.frac (4511640942085019167024141773636918247587722620903143691014059935519755148869361054212987315152884307388992894179485247966121883549929369229097207706743919623239153379277812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6ffee8cb1813e26
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4511640942082337068907454785477985254302991555287050469264307529270315983301537292453193551154326682100525531352098303314860894153376795427174684103060770947163532866106936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4511640942082337068907454785477985254302991555287050469264307529270315983301537292453193551154326682100525531352098303314860894153376795427174684103060770947163532866106936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082F03AtanShifted.hi) = q11EdgeS003G010082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4511640942085019167024141773636918247587722620903143691014059935519755148869361054212987315152884307388992894179485247966121883549929369229097207706743919623239153379277812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4511640942085019167024141773636918247587722620903143691014059935519755148869361054212987315152884307388992894179485247966121883549929369229097207706743919623239153379277812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082F03AtanShifted.lo) = q11EdgeS003G010082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G010082F03AtanValue_exact : atanI q11EdgeS003G010082F03AtanArgument = q11EdgeS003G010082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G010082F03AtanArgument q11EdgeS003G010082F03AtanMagnitude q11EdgeS003G010082F03AtanPositive q11EdgeS003G010082F03AtanValue
    q11EdgeS003G010082F03AtanMagnitude_exact q11EdgeS003G010082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F03AtanArgument = N3.frac (1857565689053734022709) (76029228012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt7 : (0 : Int) * 76029228012500000000 ≤ (1857565689053734022709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1857565689053734022709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G010082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082F03AtanPositive.lo = N3.frac (4511640942082337068907454785477985254302991555287050469264307529270315983301537292453193551154326682100525531352098303314860894153376795427174684103060770947163532866106936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c996aab790a39885
  have hBridge10 : q11EdgeS003G010082F03AtanPositive.hi = N3.frac (4511640942085019167024141773636918247587722620903143691014059935519755148869361054212987315152884307388992894179485247966121883549929369229097207706743919623239153379277812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6ffee8cb1813e26
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1682131473567 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4511640942082337068907454785477985254302991555287050469264307529270315983301537292453193551154326682100525531352098303314860894153376795427174684103060770947163532866106936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1014399576754473697554780593559853844757476715433087100586348623301038322712580804957835606722718400576026849310534645554918510961791956211752232686870738880112748749737951232 rfl
  have hInt13 : (4511640942082337068907454785477985254302991555287050469264307529270315983301537292453193551154326682100525531352098303314860894153376795427174684103060770947163532866106936807 : Int) * 1099511627776 < ((1682131473567 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1934598021899160513140102004312130231474496103847109968259148570216768614468390501536502419453688654601206964419984222417285315460396194389991437818398099519887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G010082F03AtanPositive.lo) = N3.frac (1682131473567) 1099511627776 := root129_rdn_cert (1682131473567 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1682131473569 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4511640942085019167024141773636918247587722620903143691014059935519755148869361054212987315152884307388992894179485247966121883549929369229097207706743919623239153379277812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1014400044234293825767150837494600770471226443983285152034543450348307007934073262571578677606123007989006261699202879994511068253810731333448871954526758585878453218101428223 rfl
  have hInt17 : (4511640942085019167024141773636918247587722620903143691014059935519755148869361054212987315152884307388992894179485247966121883549929369229097207706743919623239153379277812249 : Int) * 1099511627776 ≤ (1682131473569 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1934597554419340384927731760377383305760746375296911916810953743169499929246898043922759348570284047188227552031315987977692758168377419268294798550742079814121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G010082F03AtanPositive.hi) = N3.frac (1682131473569) 1099511627776 := root129_rup_cert (1682131473569 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G010082F03AtanValue.lo = N3.frac (1682131473567) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G010082F03AtanValue.hi = N3.frac (1682131473569) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682131473567 : Int) * 1099511627776 = (1682131473567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G010082F03AtanPositive.lo) = q11EdgeS003G010082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682131473569 : Int) * 1099511627776 = (1682131473569 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G010082F03AtanPositive.hi) = q11EdgeS003G010082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G010082F03 : EV := ⟨⟨((2697073952707 : Rat) / 549755813888), ((2697073952711 : Rat) / 549755813888)⟩, ⟨((3896736292447 : Rat) / 2199023255552), ((3896736292449 : Rat) / 2199023255552)⟩, ⟨((1682131473567 : Rat) / 1099511627776), ((1682131473569 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G010082F03AtU_exact : edge q11EdgeS003G010082F03U q11EdgeS003G010082Y = q11EdgeS003G010082F03 := by
  refine q11Edge082_exact q11EdgeS003G010082F03U q11EdgeS003G010082Y q11EdgeS003G010082F03LogArgument q11EdgeS003G010082F03AtanArgument q11EdgeS003G010082F03LogValue q11EdgeS003G010082F03AtanValue q11EdgeS003G010082F03
    q11EdgeS003G010082F03LogArgument_exact q11EdgeS003G010082F03AtanArgument_exact q11EdgeS003G010082F03LogValue_exact q11EdgeS003G010082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F03U = N3.frac (1857565689053734022709) (316027281943320205000) := rfl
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
  have hInt18 : (0 : Int) * 316027281943320205000 ≤ (1857565689053734022709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1857565689053734022709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G010082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63205456388664041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63205456388664040 rfl
  have hInt22 : (0 : Int) * 63205456388664041 ≤ (15205845602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15205845602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G010082F03LogValue.lo = N3.frac (3896736292447) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G010082F03LogValue.hi = N3.frac (3896736292449) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3896736292447 : Int) * (2199023255552 : Int) = (3896736292447 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F03LogValue.lo) = N3.frac (3896736292447) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3896736292449 : Int) * (2199023255552 : Int) = (3896736292449 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F03LogValue.hi) = N3.frac (3896736292449) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G010082F03AtanValue.lo = N3.frac (1682131473567) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G010082F03AtanValue.hi = N3.frac (1682131473569) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3896736292447 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1697713036895 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F03LogValue.lo) - (1 : Rat)) = N3.frac (1697713036895) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (138990268476449956467816005632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1857565689053734022709 : Int) * (1697713036895 : Int) * (138990268476449956467816005632000 : Int) = (630722697439073609306576256969711 : Int) * 316027281943320205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F03LogValue.lo) - (1 : Rat))) = N3.frac (630722697439073609306576256969711) (138990268476449956467816005632000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15205845602500000 : Int) * (1682131473567 : Int) * (2171722944944530569809625088 : Int) = (799319733442675373097421875 : Int) * 63205456388664041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G010082Y * q11EdgeS003G010082F03AtanValue.lo) = N3.frac (799319733442675373097421875) (2171722944944530569809625088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (138990268476449956467816005632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (138990268476449956467816005632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((630722697439073609306576256969711 : Int) * 2171722944944530569809625088 + (799319733442675373097421875 : Int) * 138990268476449956467816005632000) * (138990268476449956467816005632000 : Int) = (681879160379404833184811256969711 : Int) * 138990268476449956467816005632000 * 2171722944944530569809625088 := rfl
  have hBridge57 : ((q11EdgeS003G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F03AtanValue.lo)) = N3.frac (681879160379404833184811256969711) (138990268476449956467816005632000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3896736292449 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1697713036897 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F03LogValue.hi) - (1 : Rat)) = N3.frac (1697713036897) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1857565689053734022709 : Int) * (1697713036897 : Int) * (694951342382249782339080028160000 : Int) = (3153613487199083177910988752893973 : Int) * 316027281943320205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F03LogValue.hi) - (1 : Rat))) = N3.frac (3153613487199083177910988752893973) (694951342382249782339080028160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15205845602500000 : Int) * (1682131473569 : Int) * (2171722944944530569809625088 : Int) = (799319733443625738447578125 : Int) * 63205456388664041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G010082Y * q11EdgeS003G010082F03AtanValue.hi) = N3.frac (799319733443625738447578125) (2171722944944530569809625088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3153613487199083177910988752893973 : Int) * 2171722944944530569809625088 + (799319733443625738447578125 : Int) * 694951342382249782339080028160000) * (694951342382249782339080028160000 : Int) = (3409395801901043414214213752893973 : Int) * 694951342382249782339080028160000 * 2171722944944530569809625088 := rfl
  have hBridge77 : ((q11EdgeS003G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F03AtanValue.hi)) = N3.frac (3409395801901043414214213752893973) (694951342382249782339080028160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (138990268476449956467816005632000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5394147905414 : Int) * 138990268476449956467816005632000 ≤ (681879160379404833184811256969711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119528213652378707098739446644736 rfl
  have hInt80 : (681879160379404833184811256969711 : Int) * 1099511627776 < ((5394147905414 : Int)+1) * 138990268476449956467816005632000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19462054824071249369076558987263 rfl
  have hBridge81 : (rdn ((q11EdgeS003G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F03AtanValue.lo))) = N3.frac (5394147905414) 1099511627776 := root129_rdn_cert (5394147905414 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (694951342382249782339080028160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5394147905422 : Int)-1) * 694951342382249782339080028160000 < (3409395801901043414214213752893973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152191901533087509100387314434047 rfl
  have hInt84 : (3409395801901043414214213752893973 : Int) * 1099511627776 ≤ (5394147905422 : Int) * 694951342382249782339080028160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 542759440849162273238692713725952 rfl
  have hBridge85 : (rup ((q11EdgeS003G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F03AtanValue.hi))) = N3.frac (5394147905422) 1099511627776 := root129_rup_cert (5394147905422 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G010082F03.g.lo = N3.frac (2697073952707) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5394147905414 : Int) * 549755813888 = (2697073952707 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F03AtanValue.lo))) = q11EdgeS003G010082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G010082F03.g.hi = N3.frac (2697073952711) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5394147905422 : Int) * 549755813888 = (2697073952711 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F03AtanValue.hi))) = q11EdgeS003G010082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G010082F03.l.lo = N3.frac (3896736292447) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3896736292447 : Int) * 2199023255552 = (3896736292447 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F03LogValue.lo) = q11EdgeS003G010082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G010082F03.l.hi = N3.frac (3896736292449) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3896736292449 : Int) * 2199023255552 = (3896736292449 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F03LogValue.hi) = q11EdgeS003G010082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G010082F03.a.lo = N3.frac (1682131473567) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1682131473567 : Int) * 1099511627776 = (1682131473567 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G010082F03AtanValue.lo = q11EdgeS003G010082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G010082F03.a.hi = N3.frac (1682131473569) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1682131473569 : Int) * 1099511627776 = (1682131473569 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G010082F03AtanValue.hi = q11EdgeS003G010082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G010082F03_exact : edge (q11EdgeS003G010082X + frequencyEdge 3) q11EdgeS003G010082Y = q11EdgeS003G010082F03 := by
  rw [q11EdgeS003G010082F03U_exact]
  exact q11EdgeS003G010082F03AtU_exact

end Li2Lean.P0.Q11Data
end
