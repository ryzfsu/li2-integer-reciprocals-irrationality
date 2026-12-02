/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G005.Coordinates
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
def q11EdgeS003G005082P02U : Rat := ((95016909228667562989 : Rat) / 50466150063568805000)
def q11EdgeS003G005082P02LogArgument : Rat := ((9150439916786909614869016365328282614121 : Rat) / 2546832302238645700942492969128025000000)
def q11EdgeS003G005082P02AtanArgument : Rat := ((95016909228667562989 : Rat) / 11055626505000000000)
theorem q11EdgeS003G005082P02U_exact : q11EdgeS003G005082X - pinnedEdge 2 = q11EdgeS003G005082P02U := by
  have hBridge1 : q11EdgeS003G005082X = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120249984260451965489 : Int) * 32 - (16 : Int) * 50466150063568805000) * (50466150063568805000 : Int) = (95016909228667562989 : Int) * 50466150063568805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G005082X - pinnedEdge 2) = N3.frac (95016909228667562989) (50466150063568805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G005082P02U = N3.frac (95016909228667562989) (50466150063568805000) := rfl
  have hInt9 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (95016909228667562989 : Int) * 50466150063568805000 = (95016909228667562989 : Int) * 50466150063568805000 := rfl
  have hBridge12 : (q11EdgeS003G005082X - pinnedEdge 2) = q11EdgeS003G005082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G005082P02LogArgument_exact : q11EdgeS003G005082P02U ^ 2 + q11EdgeS003G005082Y ^ 2 = q11EdgeS003G005082P02LogArgument := by
  have hBridge1 : q11EdgeS003G005082P02U = N3.frac (95016909228667562989) (50466150063568805000) := rfl
  have hInt2 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95016909228667562989 : Int) * (95016909228667562989 : Int) * (2546832302238645700942492969128025000000 : Int) = (9028213039368851099844016365328282614121 : Int) * 50466150063568805000 * 50466150063568805000 := rfl
  have hBridge6 : (q11EdgeS003G005082P02U * q11EdgeS003G005082P02U) = N3.frac (9028213039368851099844016365328282614121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P02U ^ 2) = (q11EdgeS003G005082P02U * q11EdgeS003G005082P02U) := pow_two q11EdgeS003G005082P02U
  have hBridge8 : (q11EdgeS003G005082P02U ^ 2) = N3.frac (9028213039368851099844016365328282614121) (2546832302238645700942492969128025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt10 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101873292089545828037699718765121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2211125301000000 : Int) * (2211125301000000 : Int) * (101873292089545828037699718765121 : Int) = (4889075096722340601000000000000 : Int) * 10093230012713761 * 10093230012713761 := rfl
  have hBridge14 : (q11EdgeS003G005082Y * q11EdgeS003G005082Y) = N3.frac (4889075096722340601000000000000) (101873292089545828037699718765121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G005082Y ^ 2) = (q11EdgeS003G005082Y * q11EdgeS003G005082Y) := pow_two q11EdgeS003G005082Y
  have hBridge16 : (q11EdgeS003G005082Y ^ 2) = N3.frac (4889075096722340601000000000000) (101873292089545828037699718765121) := hBridge15.trans hBridge14
  have hInt17 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101873292089545828037699718765121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9028213039368851099844016365328282614121 : Int) * 101873292089545828037699718765121 + (4889075096722340601000000000000 : Int) * 2546832302238645700942492969128025000000) * (2546832302238645700942492969128025000000 : Int) = (9150439916786909614869016365328282614121 : Int) * 2546832302238645700942492969128025000000 * 101873292089545828037699718765121 := rfl
  have hBridge21 : ((q11EdgeS003G005082P02U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = N3.frac (9150439916786909614869016365328282614121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G005082P02LogArgument = N3.frac (9150439916786909614869016365328282614121) (2546832302238645700942492969128025000000) := rfl
  have hInt23 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9150439916786909614869016365328282614121 : Int) * 2546832302238645700942492969128025000000 = (9150439916786909614869016365328282614121 : Int) * 2546832302238645700942492969128025000000 := rfl
  have hBridge26 : ((q11EdgeS003G005082P02U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = q11EdgeS003G005082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G005082P02AtanArgument_exact : q11EdgeS003G005082P02U / q11EdgeS003G005082Y = q11EdgeS003G005082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G005082P02U = N3.frac (95016909228667562989) (50466150063568805000) := rfl
  have hBridge2 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2211125301000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95016909228667562989 : Int) * 10093230012713761 * (11055626505000000000 : Int) = (95016909228667562989 : Int) * 50466150063568805000 * (2211125301000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G005082P02U / q11EdgeS003G005082Y) = N3.frac (95016909228667562989) (11055626505000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G005082P02AtanArgument = N3.frac (95016909228667562989) (11055626505000000000) := rfl
  have hInt10 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95016909228667562989 : Int) * 11055626505000000000 = (95016909228667562989 : Int) * 11055626505000000000 := rfl
  have hBridge13 : (q11EdgeS003G005082P02U / q11EdgeS003G005082Y) = q11EdgeS003G005082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G005082P02LogK : Int := 2
def q11EdgeS003G005082P02LogDown : Rat := ((493800429995 : Rat) / 549755813888)
def q11EdgeS003G005082P02LogUp : Rat := ((987600859991 : Rat) / 1099511627776)
def q11EdgeS003G005082P02LogY : Rat := ((-55955383893 : Rat) / 1043556243883)
theorem q11EdgeS003G005082P02LogK_exact : logRed q11EdgeS003G005082P02LogArgument = q11EdgeS003G005082P02LogK := by
  have hBridge1 : q11EdgeS003G005082P02LogArgument = N3.frac (9150439916786909614869016365328282614121) (2546832302238645700942492969128025000000) := rfl
  have hInt2 : (2546832302238645700942492969128025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (389233710306559217087504762783725392281 : Int) * 9150439916786909614869016365328282614121 + (-1398466509403677959690548751198354379715 : Int) * 2546832302238645700942492969128025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G005082P02LogArgument.num = (9150439916786909614869016365328282614121 : Int) ∧ q11EdgeS003G005082P02LogArgument.den = (2546832302238645700942492969128025000000 : Nat) := N3.canonical hInt2 (389233710306559217087504762783725392281) (-1398466509403677959690548751198354379715) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 9150439916786909614869016365328282614121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9150439916786909614869016365328282614121 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9150439916786909614869016365328282614121 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2546832302238645700942492969128025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2546832302238645700942492969128025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2546832302238645700942492969128025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10187329208954582803769971876512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9150439916786909614869016365328282614121 : Int) * 1 * (10187329208954582803769971876512100000000 : Int) = (9150439916786909614869016365328282614121 : Int) * 2546832302238645700942492969128025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G005082P02LogArgument / pow2z (2 : Int)) = N3.frac (9150439916786909614869016365328282614121) (10187329208954582803769971876512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10187329208954582803769971876512100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10187329208954582803769971876512099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (9150439916786909614869016365328282614121 : Int) * 3 ≤ (4 : Int) * 10187329208954582803769971876512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13297997085457602370472838410063552157637 rfl
  have hBridge42 : (q11EdgeS003G005082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10187329208954582803769971876512100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10187329208954582803769971876512099999999 rfl
  have hInt45 : (2 : Int) * 10187329208954582803769971876512100000000 ≤ (9150439916786909614869016365328282614121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7076661332451563237067105342960647842363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G005082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G005082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G005082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9150439916786909614869016365328282614121 : Int) - (Nat.log2 2546832302238645700942492969128025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G005082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G005082P02LogDown_exact : rdn (q11EdgeS003G005082P02LogArgument / pow2z q11EdgeS003G005082P02LogK) = q11EdgeS003G005082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G005082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G005082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P02LogArgument = N3.frac (9150439916786909614869016365328282614121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10187329208954582803769971876512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9150439916786909614869016365328282614121 : Int) * 1 * (10187329208954582803769971876512100000000 : Int) = (9150439916786909614869016365328282614121 : Int) * 2546832302238645700942492969128025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P02LogArgument / pow2z q11EdgeS003G005082P02LogK) = N3.frac (9150439916786909614869016365328282614121) (10187329208954582803769971876512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10187329208954582803769971876512100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (987600859990 : Int) * 10187329208954582803769971876512100000000 ≤ (9150439916786909614869016365328282614121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8068592518327797488619064021862193424896 rfl
  have hInt18 : (9150439916786909614869016365328282614121 : Int) * 1099511627776 < ((987600859990 : Int)+1) * 10187329208954582803769971876512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2118736690626785315150907854649906575103 rfl
  have hBridge19 : (rdn (q11EdgeS003G005082P02LogArgument / pow2z q11EdgeS003G005082P02LogK)) = N3.frac (987600859990) 1099511627776 := root129_rdn_cert (987600859990 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082P02LogDown = N3.frac (493800429995) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (987600859990 : Int) * 549755813888 = (493800429995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G005082P02LogArgument / pow2z q11EdgeS003G005082P02LogK)) = q11EdgeS003G005082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082P02LogUp_exact : rup (q11EdgeS003G005082P02LogArgument / pow2z q11EdgeS003G005082P02LogK) = q11EdgeS003G005082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G005082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G005082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P02LogArgument = N3.frac (9150439916786909614869016365328282614121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10187329208954582803769971876512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9150439916786909614869016365328282614121 : Int) * 1 * (10187329208954582803769971876512100000000 : Int) = (9150439916786909614869016365328282614121 : Int) * 2546832302238645700942492969128025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P02LogArgument / pow2z q11EdgeS003G005082P02LogK) = N3.frac (9150439916786909614869016365328282614121) (10187329208954582803769971876512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10187329208954582803769971876512100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((987600859991 : Int)-1) * 10187329208954582803769971876512100000000 < (9150439916786909614869016365328282614121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8068592518327797488619064021862193424895 rfl
  have hInt18 : (9150439916786909614869016365328282614121 : Int) * 1099511627776 ≤ (987600859991 : Int) * 10187329208954582803769971876512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2118736690626785315150907854649906575104 rfl
  have hBridge19 : (rup (q11EdgeS003G005082P02LogArgument / pow2z q11EdgeS003G005082P02LogK)) = N3.frac (987600859991) 1099511627776 := root129_rup_cert (987600859991 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082P02LogUp = N3.frac (987600859991) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (987600859991 : Int) * 1099511627776 = (987600859991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G005082P02LogArgument / pow2z q11EdgeS003G005082P02LogK)) = q11EdgeS003G005082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082P02LogY_exact : logCoordinate q11EdgeS003G005082P02LogDown = q11EdgeS003G005082P02LogY := by
  have hBridge1 : q11EdgeS003G005082P02LogDown = N3.frac (493800429995) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((493800429995 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-55955383893 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G005082P02LogDown - (1 : Rat)) = N3.frac (-55955383893) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((493800429995 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1043556243883 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G005082P02LogDown + (1 : Rat)) = N3.frac (1043556243883) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-55955383893 : Int) * 549755813888 * (1043556243883 : Int) = (-55955383893 : Int) * 549755813888 * (1043556243883 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G005082P02LogDown - (1 : Rat)) / (q11EdgeS003G005082P02LogDown + (1 : Rat))) = N3.frac (-55955383893) (1043556243883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G005082P02LogDown = ((q11EdgeS003G005082P02LogDown - (1 : Rat)) / (q11EdgeS003G005082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G005082P02LogDown = N3.frac (-55955383893) (1043556243883) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G005082P02LogY = N3.frac (-55955383893) (1043556243883) := rfl
  have hInt23 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-55955383893 : Int) * 1043556243883 = (-55955383893 : Int) * 1043556243883 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G005082P02LogDown = q11EdgeS003G005082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G005082P02LogH0 : Rat := ((590250101848037858854411159163965272389434179013424809483631243847101066520050961507322102031659805141183315327424052880428 : Rat) / 589683992667532699005947933166774322222672820195554054944063843959846604231110019557530972197330848785911108191544214467865)
def q11EdgeS003G005082P02LogH1 : Rat := ((542422496539254145594418185106556290500945180794089727877466218466075408863367256946835320333589761 : Rat) / 1624459437760570978601735928143711746900504685609764171786686537365434699691837016008002439901416355)
def q11EdgeS003G005082P02LogH2 : Rat := ((99650356113829570780217249888575668406607861201450136324527785537554336608 : Rat) / 497228364446529720975357074046095328871614379834516631755692545861678201065)
def q11EdgeS003G005082P02LogH3 : Rat := ((13074602269799942021174874714946398709945348497671 : Rat) / 91317532711436440543971531651018449154731432755517)
def q11EdgeS003G005082P02LogH4 : Rat := ((12007285020498666158613620 : Rat) / 107811953780572342116851211)
def q11EdgeS003G005082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082P02LogP1 : Rat := ((3131004986613003835449 : Rat) / 1089009634147195374917689)
def q11EdgeS003G005082P02LogP2 : Rat := ((9803192226195496326831658799703184669031601 : Rat) / 1185941983265408318752877034428811027983525100721)
def q11EdgeS003G005082P02LogP3 : Rat := ((30693843744943933244356269302159444613193666387458893065585023849 : Rat) / 1291502245315661612923005387132715139926271116453289952612188430809553769)
def q11EdgeS003G005082P02LogP4 : Rat := ((96102577823739811218853564325674172866132689088781801782934388240175480238451136623201 : Rat) / 1406458387671490024763407729994555625022081978882912702845616049667043030036222524682253194719841)
def q11EdgeS003G005082P02LogP5 : Rat := ((300897650392493626895417762869749997527610067384183601695610736662860840686678988463585586117381723319652249 : Rat) / 1531646734201383633781682943290322914864085247261179363491074919376224946054831219629950577135924282560808073224790167449)
def q11EdgeS003G005082P02LogP6 : Rat := ((942112043839033816550967609624332781874754723147858073029405157245570614616981594834805720381672144939931348125673667273898774801 : Rat) / 1667978049655395388600407193131144713946469345444038773600967758780497384127205819751105293845300395117286121355282980999921978344762644902105361)
theorem q11EdgeS003G005082P02LogH6_exact : hsum (q11EdgeS003G005082P02LogY ^ 2) 6 0 = q11EdgeS003G005082P02LogH6 := by
  have hBridge1 : q11EdgeS003G005082P02LogY = N3.frac (-55955383893) (1043556243883) := rfl
  have hInt2 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55955383893 : Int) * (-55955383893 : Int) * (1089009634147195374917689 : Int) = (3131004986613003835449 : Int) * 1043556243883 * 1043556243883 := rfl
  have hBridge6 : (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) = N3.frac (3131004986613003835449) (1089009634147195374917689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P02LogY ^ 2) = (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) := pow_two q11EdgeS003G005082P02LogY
  have hBridge8 : (q11EdgeS003G005082P02LogY ^ 2) = N3.frac (3131004986613003835449) (1089009634147195374917689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G005082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G005082P02LogH5_exact : hsum (q11EdgeS003G005082P02LogY ^ 2) 5 1 = q11EdgeS003G005082P02LogH5 := by
  have hBridge1 : q11EdgeS003G005082P02LogY = N3.frac (-55955383893) (1043556243883) := rfl
  have hInt2 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55955383893 : Int) * (-55955383893 : Int) * (1089009634147195374917689 : Int) = (3131004986613003835449 : Int) * 1043556243883 * 1043556243883 := rfl
  have hBridge6 : (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) = N3.frac (3131004986613003835449) (1089009634147195374917689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P02LogY ^ 2) = (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) := pow_two q11EdgeS003G005082P02LogY
  have hBridge8 : (q11EdgeS003G005082P02LogY ^ 2) = N3.frac (3131004986613003835449) (1089009634147195374917689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3131004986613003835449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1089009634147195374917689 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G005082P02LogY ^ 2) * q11EdgeS003G005082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082P02LogY ^ 2) * q11EdgeS003G005082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082P02LogY ^ 2) * q11EdgeS003G005082P02LogH6)) = q11EdgeS003G005082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P02LogY ^ 2) 5 0 q11EdgeS003G005082P02LogH6 q11EdgeS003G005082P02LogH5 q11EdgeS003G005082P02LogH6_exact hBridge32
theorem q11EdgeS003G005082P02LogH4_exact : hsum (q11EdgeS003G005082P02LogY ^ 2) 4 2 = q11EdgeS003G005082P02LogH4 := by
  have hBridge1 : q11EdgeS003G005082P02LogY = N3.frac (-55955383893) (1043556243883) := rfl
  have hInt2 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55955383893 : Int) * (-55955383893 : Int) * (1089009634147195374917689 : Int) = (3131004986613003835449 : Int) * 1043556243883 * 1043556243883 := rfl
  have hBridge6 : (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) = N3.frac (3131004986613003835449) (1089009634147195374917689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P02LogY ^ 2) = (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) := pow_two q11EdgeS003G005082P02LogY
  have hBridge8 : (q11EdgeS003G005082P02LogY ^ 2) = N3.frac (3131004986613003835449) (1089009634147195374917689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P02LogH4 = N3.frac (12007285020498666158613620) (107811953780572342116851211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11979105975619149124094579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3131004986613003835449 : Int) * (1 : Int) * (11979105975619149124094579 : Int) = (3131004986613003835449 : Int) * 1089009634147195374917689 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G005082P02LogY ^ 2) * q11EdgeS003G005082P02LogH5) = N3.frac (3131004986613003835449) (11979105975619149124094579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11979105975619149124094579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (107811953780572342116851211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11979105975619149124094579 + (3131004986613003835449 : Int) * 9) * (107811953780572342116851211 : Int) = (12007285020498666158613620 : Int) * 9 * 11979105975619149124094579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082P02LogY ^ 2) * q11EdgeS003G005082P02LogH5)) = N3.frac (12007285020498666158613620) (107811953780572342116851211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107811953780572342116851211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107811953780572342116851211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12007285020498666158613620 : Int) * 107811953780572342116851211 = (12007285020498666158613620 : Int) * 107811953780572342116851211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082P02LogY ^ 2) * q11EdgeS003G005082P02LogH5)) = q11EdgeS003G005082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P02LogY ^ 2) 4 1 q11EdgeS003G005082P02LogH5 q11EdgeS003G005082P02LogH4 q11EdgeS003G005082P02LogH5_exact hBridge32
theorem q11EdgeS003G005082P02LogH3_exact : hsum (q11EdgeS003G005082P02LogY ^ 2) 3 3 = q11EdgeS003G005082P02LogH3 := by
  have hBridge1 : q11EdgeS003G005082P02LogY = N3.frac (-55955383893) (1043556243883) := rfl
  have hInt2 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55955383893 : Int) * (-55955383893 : Int) * (1089009634147195374917689 : Int) = (3131004986613003835449 : Int) * 1043556243883 * 1043556243883 := rfl
  have hBridge6 : (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) = N3.frac (3131004986613003835449) (1089009634147195374917689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P02LogY ^ 2) = (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) := pow_two q11EdgeS003G005082P02LogY
  have hBridge8 : (q11EdgeS003G005082P02LogY ^ 2) = N3.frac (3131004986613003835449) (1089009634147195374917689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P02LogH3 = N3.frac (13074602269799942021174874714946398709945348497671) (91317532711436440543971531651018449154731432755517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P02LogH4 = N3.frac (12007285020498666158613620) (107811953780572342116851211) := rfl
  have hInt19 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (107811953780572342116851211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13045361815919491506281647378716921307818776107931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3131004986613003835449 : Int) * (12007285020498666158613620 : Int) * (13045361815919491506281647378716921307818776107931 : Int) = (4177207697207216413318190889925343160938912820 : Int) * 1089009634147195374917689 * 107811953780572342116851211 := rfl
  have hBridge23 : ((q11EdgeS003G005082P02LogY ^ 2) * q11EdgeS003G005082P02LogH4) = N3.frac (4177207697207216413318190889925343160938912820) (13045361815919491506281647378716921307818776107931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13045361815919491506281647378716921307818776107931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91317532711436440543971531651018449154731432755517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13045361815919491506281647378716921307818776107931 + (4177207697207216413318190889925343160938912820 : Int) * 7) * (91317532711436440543971531651018449154731432755517 : Int) = (13074602269799942021174874714946398709945348497671 : Int) * 7 * 13045361815919491506281647378716921307818776107931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082P02LogY ^ 2) * q11EdgeS003G005082P02LogH4)) = N3.frac (13074602269799942021174874714946398709945348497671) (91317532711436440543971531651018449154731432755517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91317532711436440543971531651018449154731432755517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91317532711436440543971531651018449154731432755517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13074602269799942021174874714946398709945348497671 : Int) * 91317532711436440543971531651018449154731432755517 = (13074602269799942021174874714946398709945348497671 : Int) * 91317532711436440543971531651018449154731432755517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082P02LogY ^ 2) * q11EdgeS003G005082P02LogH4)) = q11EdgeS003G005082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P02LogY ^ 2) 3 2 q11EdgeS003G005082P02LogH4 q11EdgeS003G005082P02LogH3 q11EdgeS003G005082P02LogH4_exact hBridge32
theorem q11EdgeS003G005082P02LogH2_exact : hsum (q11EdgeS003G005082P02LogY ^ 2) 2 4 = q11EdgeS003G005082P02LogH2 := by
  have hBridge1 : q11EdgeS003G005082P02LogY = N3.frac (-55955383893) (1043556243883) := rfl
  have hInt2 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55955383893 : Int) * (-55955383893 : Int) * (1089009634147195374917689 : Int) = (3131004986613003835449 : Int) * 1043556243883 * 1043556243883 := rfl
  have hBridge6 : (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) = N3.frac (3131004986613003835449) (1089009634147195374917689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P02LogY ^ 2) = (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) := pow_two q11EdgeS003G005082P02LogY
  have hBridge8 : (q11EdgeS003G005082P02LogY ^ 2) = N3.frac (3131004986613003835449) (1089009634147195374917689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P02LogH2 = N3.frac (99650356113829570780217249888575668406607861201450136324527785537554336608) (497228364446529720975357074046095328871614379834516631755692545861678201065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P02LogH3 = N3.frac (13074602269799942021174874714946398709945348497671) (91317532711436440543971531651018449154731432755517) := rfl
  have hInt19 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91317532711436440543971531651018449154731432755517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99445672889305944195071414809219065774322875966903326351138509172335640213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3131004986613003835449 : Int) * (13074602269799942021174874714946398709945348497671 : Int) * (99445672889305944195071414809219065774322875966903326351138509172335640213 : Int) = (40936644904725317029167015871320526456997046909361994677855273043739279 : Int) * 1089009634147195374917689 * 91317532711436440543971531651018449154731432755517 := rfl
  have hBridge23 : ((q11EdgeS003G005082P02LogY ^ 2) * q11EdgeS003G005082P02LogH3) = N3.frac (40936644904725317029167015871320526456997046909361994677855273043739279) (99445672889305944195071414809219065774322875966903326351138509172335640213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99445672889305944195071414809219065774322875966903326351138509172335640213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (497228364446529720975357074046095328871614379834516631755692545861678201065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99445672889305944195071414809219065774322875966903326351138509172335640213 + (40936644904725317029167015871320526456997046909361994677855273043739279 : Int) * 5) * (497228364446529720975357074046095328871614379834516631755692545861678201065 : Int) = (99650356113829570780217249888575668406607861201450136324527785537554336608 : Int) * 5 * 99445672889305944195071414809219065774322875966903326351138509172335640213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082P02LogY ^ 2) * q11EdgeS003G005082P02LogH3)) = N3.frac (99650356113829570780217249888575668406607861201450136324527785537554336608) (497228364446529720975357074046095328871614379834516631755692545861678201065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (497228364446529720975357074046095328871614379834516631755692545861678201065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (497228364446529720975357074046095328871614379834516631755692545861678201065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99650356113829570780217249888575668406607861201450136324527785537554336608 : Int) * 497228364446529720975357074046095328871614379834516631755692545861678201065 = (99650356113829570780217249888575668406607861201450136324527785537554336608 : Int) * 497228364446529720975357074046095328871614379834516631755692545861678201065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082P02LogY ^ 2) * q11EdgeS003G005082P02LogH3)) = q11EdgeS003G005082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P02LogY ^ 2) 2 3 q11EdgeS003G005082P02LogH3 q11EdgeS003G005082P02LogH2 q11EdgeS003G005082P02LogH3_exact hBridge32
theorem q11EdgeS003G005082P02LogH1_exact : hsum (q11EdgeS003G005082P02LogY ^ 2) 1 5 = q11EdgeS003G005082P02LogH1 := by
  have hBridge1 : q11EdgeS003G005082P02LogY = N3.frac (-55955383893) (1043556243883) := rfl
  have hInt2 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55955383893 : Int) * (-55955383893 : Int) * (1089009634147195374917689 : Int) = (3131004986613003835449 : Int) * 1043556243883 * 1043556243883 := rfl
  have hBridge6 : (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) = N3.frac (3131004986613003835449) (1089009634147195374917689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P02LogY ^ 2) = (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) := pow_two q11EdgeS003G005082P02LogY
  have hBridge8 : (q11EdgeS003G005082P02LogY ^ 2) = N3.frac (3131004986613003835449) (1089009634147195374917689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P02LogH1 = N3.frac (542422496539254145594418185106556290500945180794089727877466218466075408863367256946835320333589761) (1624459437760570978601735928143711746900504685609764171786686537365434699691837016008002439901416355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P02LogH2 = N3.frac (99650356113829570780217249888575668406607861201450136324527785537554336608) (497228364446529720975357074046095328871614379834516631755692545861678201065) := rfl
  have hInt19 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (497228364446529720975357074046095328871614379834516631755692545861678201065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (541486479253523659533911976047903915633501561869921390595562179121811566563945672002667479967138785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3131004986613003835449 : Int) * (99650356113829570780217249888575668406607861201450136324527785537554336608 : Int) * (541486479253523659533911976047903915633501561869921390595562179121811566563945672002667479967138785 : Int) = (312005761910162020168736352884124955814539641389445760634679781421280766473861648055946788816992 : Int) * 1089009634147195374917689 * 497228364446529720975357074046095328871614379834516631755692545861678201065 := rfl
  have hBridge23 : ((q11EdgeS003G005082P02LogY ^ 2) * q11EdgeS003G005082P02LogH2) = N3.frac (312005761910162020168736352884124955814539641389445760634679781421280766473861648055946788816992) (541486479253523659533911976047903915633501561869921390595562179121811566563945672002667479967138785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (541486479253523659533911976047903915633501561869921390595562179121811566563945672002667479967138785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1624459437760570978601735928143711746900504685609764171786686537365434699691837016008002439901416355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 541486479253523659533911976047903915633501561869921390595562179121811566563945672002667479967138785 + (312005761910162020168736352884124955814539641389445760634679781421280766473861648055946788816992 : Int) * 3) * (1624459437760570978601735928143711746900504685609764171786686537365434699691837016008002439901416355 : Int) = (542422496539254145594418185106556290500945180794089727877466218466075408863367256946835320333589761 : Int) * 3 * 541486479253523659533911976047903915633501561869921390595562179121811566563945672002667479967138785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082P02LogY ^ 2) * q11EdgeS003G005082P02LogH2)) = N3.frac (542422496539254145594418185106556290500945180794089727877466218466075408863367256946835320333589761) (1624459437760570978601735928143711746900504685609764171786686537365434699691837016008002439901416355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1624459437760570978601735928143711746900504685609764171786686537365434699691837016008002439901416355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1624459437760570978601735928143711746900504685609764171786686537365434699691837016008002439901416355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (542422496539254145594418185106556290500945180794089727877466218466075408863367256946835320333589761 : Int) * 1624459437760570978601735928143711746900504685609764171786686537365434699691837016008002439901416355 = (542422496539254145594418185106556290500945180794089727877466218466075408863367256946835320333589761 : Int) * 1624459437760570978601735928143711746900504685609764171786686537365434699691837016008002439901416355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082P02LogY ^ 2) * q11EdgeS003G005082P02LogH2)) = q11EdgeS003G005082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P02LogY ^ 2) 1 4 q11EdgeS003G005082P02LogH2 q11EdgeS003G005082P02LogH1 q11EdgeS003G005082P02LogH2_exact hBridge32
theorem q11EdgeS003G005082P02LogH0_exact : hsum (q11EdgeS003G005082P02LogY ^ 2) 0 6 = q11EdgeS003G005082P02LogH0 := by
  have hBridge1 : q11EdgeS003G005082P02LogY = N3.frac (-55955383893) (1043556243883) := rfl
  have hInt2 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55955383893 : Int) * (-55955383893 : Int) * (1089009634147195374917689 : Int) = (3131004986613003835449 : Int) * 1043556243883 * 1043556243883 := rfl
  have hBridge6 : (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) = N3.frac (3131004986613003835449) (1089009634147195374917689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P02LogY ^ 2) = (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) := pow_two q11EdgeS003G005082P02LogY
  have hBridge8 : (q11EdgeS003G005082P02LogY ^ 2) = N3.frac (3131004986613003835449) (1089009634147195374917689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P02LogH0 = N3.frac (590250101848037858854411159163965272389434179013424809483631243847101066520050961507322102031659805141183315327424052880428) (589683992667532699005947933166774322222672820195554054944063843959846604231110019557530972197330848785911108191544214467865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P02LogH1 = N3.frac (542422496539254145594418185106556290500945180794089727877466218466075408863367256946835320333589761) (1624459437760570978601735928143711746900504685609764171786686537365434699691837016008002439901416355) := rfl
  have hInt19 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1624459437760570978601735928143711746900504685609764171786686537365434699691837016008002439901416355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (589683992667532699005947933166774322222672820195554054944063843959846604231110019557530972197330848785911108191544214467865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3131004986613003835449 : Int) * (542422496539254145594418185106556290500945180794089727877466218466075408863367256946835320333589761 : Int) * (589683992667532699005947933166774322222672820195554054944063843959846604231110019557530972197330848785911108191544214467865 : Int) = (566109180505159848463225997190950166761358817870754539567399887254462288940941949791129834328956355272207135879838412563 : Int) * 1089009634147195374917689 * 1624459437760570978601735928143711746900504685609764171786686537365434699691837016008002439901416355 := rfl
  have hBridge23 : ((q11EdgeS003G005082P02LogY ^ 2) * q11EdgeS003G005082P02LogH1) = N3.frac (566109180505159848463225997190950166761358817870754539567399887254462288940941949791129834328956355272207135879838412563) (589683992667532699005947933166774322222672820195554054944063843959846604231110019557530972197330848785911108191544214467865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (589683992667532699005947933166774322222672820195554054944063843959846604231110019557530972197330848785911108191544214467865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (589683992667532699005947933166774322222672820195554054944063843959846604231110019557530972197330848785911108191544214467865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 589683992667532699005947933166774322222672820195554054944063843959846604231110019557530972197330848785911108191544214467865 + (566109180505159848463225997190950166761358817870754539567399887254462288940941949791129834328956355272207135879838412563 : Int) * 1) * (589683992667532699005947933166774322222672820195554054944063843959846604231110019557530972197330848785911108191544214467865 : Int) = (590250101848037858854411159163965272389434179013424809483631243847101066520050961507322102031659805141183315327424052880428 : Int) * 1 * 589683992667532699005947933166774322222672820195554054944063843959846604231110019557530972197330848785911108191544214467865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082P02LogY ^ 2) * q11EdgeS003G005082P02LogH1)) = N3.frac (590250101848037858854411159163965272389434179013424809483631243847101066520050961507322102031659805141183315327424052880428) (589683992667532699005947933166774322222672820195554054944063843959846604231110019557530972197330848785911108191544214467865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (589683992667532699005947933166774322222672820195554054944063843959846604231110019557530972197330848785911108191544214467865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (589683992667532699005947933166774322222672820195554054944063843959846604231110019557530972197330848785911108191544214467865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (590250101848037858854411159163965272389434179013424809483631243847101066520050961507322102031659805141183315327424052880428 : Int) * 589683992667532699005947933166774322222672820195554054944063843959846604231110019557530972197330848785911108191544214467865 = (590250101848037858854411159163965272389434179013424809483631243847101066520050961507322102031659805141183315327424052880428 : Int) * 589683992667532699005947933166774322222672820195554054944063843959846604231110019557530972197330848785911108191544214467865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082P02LogY ^ 2) * q11EdgeS003G005082P02LogH1)) = q11EdgeS003G005082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P02LogY ^ 2) 0 5 q11EdgeS003G005082P02LogH1 q11EdgeS003G005082P02LogH0 q11EdgeS003G005082P02LogH1_exact hBridge32
theorem q11EdgeS003G005082P02LogP0_exact : (q11EdgeS003G005082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G005082P02LogP0 := by
  have hBridge1 : q11EdgeS003G005082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G005082P02LogP1_exact : (q11EdgeS003G005082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G005082P02LogP1 := by
  have hBridge1 : q11EdgeS003G005082P02LogP1 = N3.frac (3131004986613003835449) (1089009634147195374917689) := rfl
  have hBridge2 : q11EdgeS003G005082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082P02LogY = N3.frac (-55955383893) (1043556243883) := rfl
  have hInt4 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55955383893 : Int) * (-55955383893 : Int) * (1089009634147195374917689 : Int) = (3131004986613003835449 : Int) * 1043556243883 * 1043556243883 := rfl
  have hBridge8 : (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) = N3.frac (3131004986613003835449) (1089009634147195374917689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P02LogY ^ 2) = (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) := pow_two q11EdgeS003G005082P02LogY
  have hBridge10 : (q11EdgeS003G005082P02LogY ^ 2) = N3.frac (3131004986613003835449) (1089009634147195374917689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3131004986613003835449 : Int) * (1089009634147195374917689 : Int) = (3131004986613003835449 : Int) * 1 * 1089009634147195374917689 := rfl
  have hBridge15 : (q11EdgeS003G005082P02LogP0 * (q11EdgeS003G005082P02LogY ^ 2)) = N3.frac (3131004986613003835449) (1089009634147195374917689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3131004986613003835449 : Int) * 1089009634147195374917689 = (3131004986613003835449 : Int) * 1089009634147195374917689 := rfl
  have hBridge19 : (q11EdgeS003G005082P02LogP0 * (q11EdgeS003G005082P02LogY ^ 2)) = q11EdgeS003G005082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P02LogY ^ 2) 0 q11EdgeS003G005082P02LogP0 q11EdgeS003G005082P02LogP1 q11EdgeS003G005082P02LogP0_exact hBridge19
theorem q11EdgeS003G005082P02LogP2_exact : (q11EdgeS003G005082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G005082P02LogP2 := by
  have hBridge1 : q11EdgeS003G005082P02LogP2 = N3.frac (9803192226195496326831658799703184669031601) (1185941983265408318752877034428811027983525100721) := rfl
  have hBridge2 : q11EdgeS003G005082P02LogP1 = N3.frac (3131004986613003835449) (1089009634147195374917689) := rfl
  have hBridge3 : q11EdgeS003G005082P02LogY = N3.frac (-55955383893) (1043556243883) := rfl
  have hInt4 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55955383893 : Int) * (-55955383893 : Int) * (1089009634147195374917689 : Int) = (3131004986613003835449 : Int) * 1043556243883 * 1043556243883 := rfl
  have hBridge8 : (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) = N3.frac (3131004986613003835449) (1089009634147195374917689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P02LogY ^ 2) = (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) := pow_two q11EdgeS003G005082P02LogY
  have hBridge10 : (q11EdgeS003G005082P02LogY ^ 2) = N3.frac (3131004986613003835449) (1089009634147195374917689) := hBridge9.trans hBridge8
  have hInt11 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1185941983265408318752877034428811027983525100721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3131004986613003835449 : Int) * (3131004986613003835449 : Int) * (1185941983265408318752877034428811027983525100721 : Int) = (9803192226195496326831658799703184669031601 : Int) * 1089009634147195374917689 * 1089009634147195374917689 := rfl
  have hBridge15 : (q11EdgeS003G005082P02LogP1 * (q11EdgeS003G005082P02LogY ^ 2)) = N3.frac (9803192226195496326831658799703184669031601) (1185941983265408318752877034428811027983525100721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1185941983265408318752877034428811027983525100721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1185941983265408318752877034428811027983525100721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9803192226195496326831658799703184669031601 : Int) * 1185941983265408318752877034428811027983525100721 = (9803192226195496326831658799703184669031601 : Int) * 1185941983265408318752877034428811027983525100721 := rfl
  have hBridge19 : (q11EdgeS003G005082P02LogP1 * (q11EdgeS003G005082P02LogY ^ 2)) = q11EdgeS003G005082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P02LogY ^ 2) 1 q11EdgeS003G005082P02LogP1 q11EdgeS003G005082P02LogP2 q11EdgeS003G005082P02LogP1_exact hBridge19
theorem q11EdgeS003G005082P02LogP3_exact : (q11EdgeS003G005082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G005082P02LogP3 := by
  have hBridge1 : q11EdgeS003G005082P02LogP3 = N3.frac (30693843744943933244356269302159444613193666387458893065585023849) (1291502245315661612923005387132715139926271116453289952612188430809553769) := rfl
  have hBridge2 : q11EdgeS003G005082P02LogP2 = N3.frac (9803192226195496326831658799703184669031601) (1185941983265408318752877034428811027983525100721) := rfl
  have hBridge3 : q11EdgeS003G005082P02LogY = N3.frac (-55955383893) (1043556243883) := rfl
  have hInt4 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55955383893 : Int) * (-55955383893 : Int) * (1089009634147195374917689 : Int) = (3131004986613003835449 : Int) * 1043556243883 * 1043556243883 := rfl
  have hBridge8 : (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) = N3.frac (3131004986613003835449) (1089009634147195374917689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P02LogY ^ 2) = (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) := pow_two q11EdgeS003G005082P02LogY
  have hBridge10 : (q11EdgeS003G005082P02LogY ^ 2) = N3.frac (3131004986613003835449) (1089009634147195374917689) := hBridge9.trans hBridge8
  have hInt11 : (1185941983265408318752877034428811027983525100721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1291502245315661612923005387132715139926271116453289952612188430809553769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9803192226195496326831658799703184669031601 : Int) * (3131004986613003835449 : Int) * (1291502245315661612923005387132715139926271116453289952612188430809553769 : Int) = (30693843744943933244356269302159444613193666387458893065585023849 : Int) * 1185941983265408318752877034428811027983525100721 * 1089009634147195374917689 := rfl
  have hBridge15 : (q11EdgeS003G005082P02LogP2 * (q11EdgeS003G005082P02LogY ^ 2)) = N3.frac (30693843744943933244356269302159444613193666387458893065585023849) (1291502245315661612923005387132715139926271116453289952612188430809553769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1291502245315661612923005387132715139926271116453289952612188430809553769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1291502245315661612923005387132715139926271116453289952612188430809553769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30693843744943933244356269302159444613193666387458893065585023849 : Int) * 1291502245315661612923005387132715139926271116453289952612188430809553769 = (30693843744943933244356269302159444613193666387458893065585023849 : Int) * 1291502245315661612923005387132715139926271116453289952612188430809553769 := rfl
  have hBridge19 : (q11EdgeS003G005082P02LogP2 * (q11EdgeS003G005082P02LogY ^ 2)) = q11EdgeS003G005082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P02LogY ^ 2) 2 q11EdgeS003G005082P02LogP2 q11EdgeS003G005082P02LogP3 q11EdgeS003G005082P02LogP2_exact hBridge19
theorem q11EdgeS003G005082P02LogP4_exact : (q11EdgeS003G005082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G005082P02LogP4 := by
  have hBridge1 : q11EdgeS003G005082P02LogP4 = N3.frac (96102577823739811218853564325674172866132689088781801782934388240175480238451136623201) (1406458387671490024763407729994555625022081978882912702845616049667043030036222524682253194719841) := rfl
  have hBridge2 : q11EdgeS003G005082P02LogP3 = N3.frac (30693843744943933244356269302159444613193666387458893065585023849) (1291502245315661612923005387132715139926271116453289952612188430809553769) := rfl
  have hBridge3 : q11EdgeS003G005082P02LogY = N3.frac (-55955383893) (1043556243883) := rfl
  have hInt4 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55955383893 : Int) * (-55955383893 : Int) * (1089009634147195374917689 : Int) = (3131004986613003835449 : Int) * 1043556243883 * 1043556243883 := rfl
  have hBridge8 : (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) = N3.frac (3131004986613003835449) (1089009634147195374917689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P02LogY ^ 2) = (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) := pow_two q11EdgeS003G005082P02LogY
  have hBridge10 : (q11EdgeS003G005082P02LogY ^ 2) = N3.frac (3131004986613003835449) (1089009634147195374917689) := hBridge9.trans hBridge8
  have hInt11 : (1291502245315661612923005387132715139926271116453289952612188430809553769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1406458387671490024763407729994555625022081978882912702845616049667043030036222524682253194719841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30693843744943933244356269302159444613193666387458893065585023849 : Int) * (3131004986613003835449 : Int) * (1406458387671490024763407729994555625022081978882912702845616049667043030036222524682253194719841 : Int) = (96102577823739811218853564325674172866132689088781801782934388240175480238451136623201 : Int) * 1291502245315661612923005387132715139926271116453289952612188430809553769 * 1089009634147195374917689 := rfl
  have hBridge15 : (q11EdgeS003G005082P02LogP3 * (q11EdgeS003G005082P02LogY ^ 2)) = N3.frac (96102577823739811218853564325674172866132689088781801782934388240175480238451136623201) (1406458387671490024763407729994555625022081978882912702845616049667043030036222524682253194719841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1406458387671490024763407729994555625022081978882912702845616049667043030036222524682253194719841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1406458387671490024763407729994555625022081978882912702845616049667043030036222524682253194719841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96102577823739811218853564325674172866132689088781801782934388240175480238451136623201 : Int) * 1406458387671490024763407729994555625022081978882912702845616049667043030036222524682253194719841 = (96102577823739811218853564325674172866132689088781801782934388240175480238451136623201 : Int) * 1406458387671490024763407729994555625022081978882912702845616049667043030036222524682253194719841 := rfl
  have hBridge19 : (q11EdgeS003G005082P02LogP3 * (q11EdgeS003G005082P02LogY ^ 2)) = q11EdgeS003G005082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P02LogY ^ 2) 3 q11EdgeS003G005082P02LogP3 q11EdgeS003G005082P02LogP4 q11EdgeS003G005082P02LogP3_exact hBridge19
theorem q11EdgeS003G005082P02LogP5_exact : (q11EdgeS003G005082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G005082P02LogP5 := by
  have hBridge1 : q11EdgeS003G005082P02LogP5 = N3.frac (300897650392493626895417762869749997527610067384183601695610736662860840686678988463585586117381723319652249) (1531646734201383633781682943290322914864085247261179363491074919376224946054831219629950577135924282560808073224790167449) := rfl
  have hBridge2 : q11EdgeS003G005082P02LogP4 = N3.frac (96102577823739811218853564325674172866132689088781801782934388240175480238451136623201) (1406458387671490024763407729994555625022081978882912702845616049667043030036222524682253194719841) := rfl
  have hBridge3 : q11EdgeS003G005082P02LogY = N3.frac (-55955383893) (1043556243883) := rfl
  have hInt4 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55955383893 : Int) * (-55955383893 : Int) * (1089009634147195374917689 : Int) = (3131004986613003835449 : Int) * 1043556243883 * 1043556243883 := rfl
  have hBridge8 : (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) = N3.frac (3131004986613003835449) (1089009634147195374917689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P02LogY ^ 2) = (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) := pow_two q11EdgeS003G005082P02LogY
  have hBridge10 : (q11EdgeS003G005082P02LogY ^ 2) = N3.frac (3131004986613003835449) (1089009634147195374917689) := hBridge9.trans hBridge8
  have hInt11 : (1406458387671490024763407729994555625022081978882912702845616049667043030036222524682253194719841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1531646734201383633781682943290322914864085247261179363491074919376224946054831219629950577135924282560808073224790167449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96102577823739811218853564325674172866132689088781801782934388240175480238451136623201 : Int) * (3131004986613003835449 : Int) * (1531646734201383633781682943290322914864085247261179363491074919376224946054831219629950577135924282560808073224790167449 : Int) = (300897650392493626895417762869749997527610067384183601695610736662860840686678988463585586117381723319652249 : Int) * 1406458387671490024763407729994555625022081978882912702845616049667043030036222524682253194719841 * 1089009634147195374917689 := rfl
  have hBridge15 : (q11EdgeS003G005082P02LogP4 * (q11EdgeS003G005082P02LogY ^ 2)) = N3.frac (300897650392493626895417762869749997527610067384183601695610736662860840686678988463585586117381723319652249) (1531646734201383633781682943290322914864085247261179363491074919376224946054831219629950577135924282560808073224790167449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1531646734201383633781682943290322914864085247261179363491074919376224946054831219629950577135924282560808073224790167449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1531646734201383633781682943290322914864085247261179363491074919376224946054831219629950577135924282560808073224790167449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (300897650392493626895417762869749997527610067384183601695610736662860840686678988463585586117381723319652249 : Int) * 1531646734201383633781682943290322914864085247261179363491074919376224946054831219629950577135924282560808073224790167449 = (300897650392493626895417762869749997527610067384183601695610736662860840686678988463585586117381723319652249 : Int) * 1531646734201383633781682943290322914864085247261179363491074919376224946054831219629950577135924282560808073224790167449 := rfl
  have hBridge19 : (q11EdgeS003G005082P02LogP4 * (q11EdgeS003G005082P02LogY ^ 2)) = q11EdgeS003G005082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P02LogY ^ 2) 4 q11EdgeS003G005082P02LogP4 q11EdgeS003G005082P02LogP5 q11EdgeS003G005082P02LogP4_exact hBridge19
theorem q11EdgeS003G005082P02LogP6_exact : (q11EdgeS003G005082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G005082P02LogP6 := by
  have hBridge1 : q11EdgeS003G005082P02LogP6 = N3.frac (942112043839033816550967609624332781874754723147858073029405157245570614616981594834805720381672144939931348125673667273898774801) (1667978049655395388600407193131144713946469345444038773600967758780497384127205819751105293845300395117286121355282980999921978344762644902105361) := rfl
  have hBridge2 : q11EdgeS003G005082P02LogP5 = N3.frac (300897650392493626895417762869749997527610067384183601695610736662860840686678988463585586117381723319652249) (1531646734201383633781682943290322914864085247261179363491074919376224946054831219629950577135924282560808073224790167449) := rfl
  have hBridge3 : q11EdgeS003G005082P02LogY = N3.frac (-55955383893) (1043556243883) := rfl
  have hInt4 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55955383893 : Int) * (-55955383893 : Int) * (1089009634147195374917689 : Int) = (3131004986613003835449 : Int) * 1043556243883 * 1043556243883 := rfl
  have hBridge8 : (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) = N3.frac (3131004986613003835449) (1089009634147195374917689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P02LogY ^ 2) = (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) := pow_two q11EdgeS003G005082P02LogY
  have hBridge10 : (q11EdgeS003G005082P02LogY ^ 2) = N3.frac (3131004986613003835449) (1089009634147195374917689) := hBridge9.trans hBridge8
  have hInt11 : (1531646734201383633781682943290322914864085247261179363491074919376224946054831219629950577135924282560808073224790167449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1667978049655395388600407193131144713946469345444038773600967758780497384127205819751105293845300395117286121355282980999921978344762644902105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (300897650392493626895417762869749997527610067384183601695610736662860840686678988463585586117381723319652249 : Int) * (3131004986613003835449 : Int) * (1667978049655395388600407193131144713946469345444038773600967758780497384127205819751105293845300395117286121355282980999921978344762644902105361 : Int) = (942112043839033816550967609624332781874754723147858073029405157245570614616981594834805720381672144939931348125673667273898774801 : Int) * 1531646734201383633781682943290322914864085247261179363491074919376224946054831219629950577135924282560808073224790167449 * 1089009634147195374917689 := rfl
  have hBridge15 : (q11EdgeS003G005082P02LogP5 * (q11EdgeS003G005082P02LogY ^ 2)) = N3.frac (942112043839033816550967609624332781874754723147858073029405157245570614616981594834805720381672144939931348125673667273898774801) (1667978049655395388600407193131144713946469345444038773600967758780497384127205819751105293845300395117286121355282980999921978344762644902105361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1667978049655395388600407193131144713946469345444038773600967758780497384127205819751105293845300395117286121355282980999921978344762644902105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1667978049655395388600407193131144713946469345444038773600967758780497384127205819751105293845300395117286121355282980999921978344762644902105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (942112043839033816550967609624332781874754723147858073029405157245570614616981594834805720381672144939931348125673667273898774801 : Int) * 1667978049655395388600407193131144713946469345444038773600967758780497384127205819751105293845300395117286121355282980999921978344762644902105361 = (942112043839033816550967609624332781874754723147858073029405157245570614616981594834805720381672144939931348125673667273898774801 : Int) * 1667978049655395388600407193131144713946469345444038773600967758780497384127205819751105293845300395117286121355282980999921978344762644902105361 := rfl
  have hBridge19 : (q11EdgeS003G005082P02LogP5 * (q11EdgeS003G005082P02LogY ^ 2)) = q11EdgeS003G005082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P02LogY ^ 2) 5 q11EdgeS003G005082P02LogP5 q11EdgeS003G005082P02LogP6 q11EdgeS003G005082P02LogP5_exact hBridge19
def q11EdgeS003G005082P02LogPositive : QI := ⟨((175777769985 : Rat) / 137438953472), ((703111079941 : Rat) / 549755813888)⟩
theorem q11EdgeS003G005082P02LogPositive_exact : logPos q11EdgeS003G005082P02LogArgument q11EdgeS003G005082P02LogK = q11EdgeS003G005082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G005082P02LogArgument q11EdgeS003G005082P02LogK q11EdgeS003G005082P02LogDown q11EdgeS003G005082P02LogUp q11EdgeS003G005082P02LogY q11EdgeS003G005082P02LogH0 q11EdgeS003G005082P02LogP6 q11EdgeS003G005082P02LogPositive
    q11EdgeS003G005082P02LogDown_exact q11EdgeS003G005082P02LogUp_exact q11EdgeS003G005082P02LogY_exact q11EdgeS003G005082P02LogH0_exact q11EdgeS003G005082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P02LogDown = N3.frac (493800429995) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G005082P02LogUp = N3.frac (987600859991) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G005082P02LogY = N3.frac (-55955383893) (1043556243883) := rfl
  have hBridge7 : q11EdgeS003G005082P02LogH0 = N3.frac (590250101848037858854411159163965272389434179013424809483631243847101066520050961507322102031659805141183315327424052880428) (589683992667532699005947933166774322222672820195554054944063843959846604231110019557530972197330848785911108191544214467865) := rfl
  have hBridge8 : q11EdgeS003G005082P02LogP6 = N3.frac (942112043839033816550967609624332781874754723147858073029405157245570614616981594834805720381672144939931348125673667273898774801) (1667978049655395388600407193131144713946469345444038773600967758780497384127205819751105293845300395117286121355282980999921978344762644902105361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (493800429995 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 493800429994 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G005082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1043556243883 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1043556243882 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-55955383893 : Int) * 1 < (0 : Int) * 1043556243883 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55955383892 rfl
  have hBridge16 : q11EdgeS003G005082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G005082P02LogY) = N3.frac (55955383893) (1043556243883) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-55955383893) (1043556243883))
  have hInt18 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (589683992667532699005947933166774322222672820195554054944063843959846604231110019557530972197330848785911108191544214467865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (615368412466060936979728233011386129113825584184107015113517070670484139384269627265183690971683883637269646874293913351604985006319795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-55955383893 : Int) * (590250101848037858854411159163965272389434179013424809483631243847101066520050961507322102031659805141183315327424052880428 : Int) * (615368412466060936979728233011386129113825584184107015113517070670484139384269627265183690971683883637269646874293913351604985006319795 : Int) = (-33027671041789307140996325607482801748671102883751469215346973349113634372299181133065974149585239636652487473432483869726281166146204 : Int) * 1043556243883 * 589683992667532699005947933166774322222672820195554054944063843959846604231110019557530972197330848785911108191544214467865 := rfl
  have hBridge22 : (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogH0) = N3.frac (-33027671041789307140996325607482801748671102883751469215346973349113634372299181133065974149585239636652487473432483869726281166146204) (615368412466060936979728233011386129113825584184107015113517070670484139384269627265183690971683883637269646874293913351604985006319795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (615368412466060936979728233011386129113825584184107015113517070670484139384269627265183690971683883637269646874293913351604985006319795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (615368412466060936979728233011386129113825584184107015113517070670484139384269627265183690971683883637269646874293913351604985006319795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-33027671041789307140996325607482801748671102883751469215346973349113634372299181133065974149585239636652487473432483869726281166146204 : Int) * (615368412466060936979728233011386129113825584184107015113517070670484139384269627265183690971683883637269646874293913351604985006319795 : Int) = (-66055342083578614281992651214965603497342205767502938430693946698227268744598362266131948299170479273304974946864967739452562332292408 : Int) * 1 * 615368412466060936979728233011386129113825584184107015113517070670484139384269627265183690971683883637269646874293913351604985006319795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogH0)) = N3.frac (-66055342083578614281992651214965603497342205767502938430693946698227268744598362266131948299170479273304974946864967739452562332292408) (615368412466060936979728233011386129113825584184107015113517070670484139384269627265183690971683883637269646874293913351604985006319795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1667978049655395388600407193131144713946469345444038773600967758780497384127205819751105293845300395117286121355282980999921978344762644902105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1740628908377676474253080086868272335510088035660982701352439732606760642854293929531521374382838678000410898046124821010833835237518971319209588763877756763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55955383893 : Int) * (942112043839033816550967609624332781874754723147858073029405157245570614616981594834805720381672144939931348125673667273898774801 : Int) * (1740628908377676474253080086868272335510088035660982701352439732606760642854293929531521374382838678000410898046124821010833835237518971319209588763877756763 : Int) = (52716241083231982703318329797138102323786532778953331877039595051109934214733162295896940002028879351378596009437096061552156722812309680293 : Int) * 1043556243883 * 1667978049655395388600407193131144713946469345444038773600967758780497384127205819751105293845300395117286121355282980999921978344762644902105361 := rfl
  have hBridge32 : ((-q11EdgeS003G005082P02LogY) * q11EdgeS003G005082P02LogP6) = N3.frac (52716241083231982703318329797138102323786532778953331877039595051109934214733162295896940002028879351378596009437096061552156722812309680293) (1740628908377676474253080086868272335510088035660982701352439732606760642854293929531521374382838678000410898046124821010833835237518971319209588763877756763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1043556243883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-55955383893 : Int) * (-55955383893 : Int) * (1089009634147195374917689 : Int) = (3131004986613003835449 : Int) * 1043556243883 * 1043556243883 := rfl
  have hBridge37 : (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) = N3.frac (3131004986613003835449) (1089009634147195374917689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G005082P02LogY ^ 2) = (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogY) := pow_two q11EdgeS003G005082P02LogY
  have hBridge39 : (q11EdgeS003G005082P02LogY ^ 2) = N3.frac (3131004986613003835449) (1089009634147195374917689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1089009634147195374917689 - (3131004986613003835449 : Int) * 1) * (1089009634147195374917689 : Int) = (1085878629160582371082240 : Int) * 1 * 1089009634147195374917689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G005082P02LogY ^ 2)) = N3.frac (1085878629160582371082240) (1089009634147195374917689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1740628908377676474253080086868272335510088035660982701352439732606760642854293929531521374382838678000410898046124821010833835237518971319209588763877756763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1089009634147195374917689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1735624436772389813093289909056861561874180817640074923656657706794087777457174425281090385085671559424641288554920925779276694503998212758263199044814766080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1085878629160582371082240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (52716241083231982703318329797138102323786532778953331877039595051109934214733162295896940002028879351378596009437096061552156722812309680293 : Int) * 1089009634147195374917689 * (1735624436772389813093289909056861561874180817640074923656657706794087777457174425281090385085671559424641288554920925779276694503998212758263199044814766080 : Int) = (52716241083231982703318329797138102323786532778953331877039595051109934214733162295896940002028879351378596009437096061552156722812309680293 : Int) * 1740628908377676474253080086868272335510088035660982701352439732606760642854293929531521374382838678000410898046124821010833835237518971319209588763877756763 * (1085878629160582371082240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G005082P02LogY) * q11EdgeS003G005082P02LogP6) / ((1 : Rat) - (q11EdgeS003G005082P02LogY ^ 2))) = N3.frac (52716241083231982703318329797138102323786532778953331877039595051109934214733162295896940002028879351378596009437096061552156722812309680293) (1735624436772389813093289909056861561874180817640074923656657706794087777457174425281090385085671559424641288554920925779276694503998212758263199044814766080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1735624436772389813093289909056861561874180817640074923656657706794087777457174425281090385085671559424641288554920925779276694503998212758263199044814766080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (867812218386194906546644954528430780937090408820037461828328853397043888728587212640545192542835779712320644277460462889638347251999106379131599522407383040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (52716241083231982703318329797138102323786532778953331877039595051109934214733162295896940002028879351378596009437096061552156722812309680293 : Int) * (867812218386194906546644954528430780937090408820037461828328853397043888728587212640545192542835779712320644277460462889638347251999106379131599522407383040 : Int) = (52716241083231982703318329797138102323786532778953331877039595051109934214733162295896940002028879351378596009437096061552156722812309680293 : Int) * 1 * 1735624436772389813093289909056861561874180817640074923656657706794087777457174425281090385085671559424641288554920925779276694503998212758263199044814766080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G005082P02LogY) * q11EdgeS003G005082P02LogP6) / ((1 : Rat) - (q11EdgeS003G005082P02LogY ^ 2)))) = N3.frac (52716241083231982703318329797138102323786532778953331877039595051109934214733162295896940002028879351378596009437096061552156722812309680293) (867812218386194906546644954528430780937090408820037461828328853397043888728587212640545192542835779712320644277460462889638347251999106379131599522407383040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G005082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G005082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G005082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G005082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((987600859991 : Int) * 549755813888 - (493800429995 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G005082P02LogUp - q11EdgeS003G005082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (987600859990 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (493800429995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (987600859990 : Int) = (1 : Int) * 1099511627776 * (493800429995 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G005082P02LogUp - q11EdgeS003G005082P02LogDown) / q11EdgeS003G005082P02LogDown) = N3.frac (1) (987600859990) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (615368412466060936979728233011386129113825584184107015113517070670484139384269627265183690971683883637269646874293913351604985006319795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (867812218386194906546644954528430780937090408820037461828328853397043888728587212640545192542835779712320644277460462889638347251999106379131599522407383040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (66821540815737007804091661498689170132155961479142884560781321711572379432101215373321979825798355037848689609364455642502152738403931191193133163225368494080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-66055342083578614281992651214965603497342205767502938430693946698227268744598362266131948299170479273304974946864967739452562332292408 : Int) * 867812218386194906546644954528430780937090408820037461828328853397043888728587212640545192542835779712320644277460462889638347251999106379131599522407383040 - (52716241083231982703318329797138102323786532778953331877039595051109934214733162295896940002028879351378596009437096061552156722812309680293 : Int) * 615368412466060936979728233011386129113825584184107015113517070670484139384269627265183690971683883637269646874293913351604985006319795) * (66821540815737007804091661498689170132155961479142884560781321711572379432101215373321979825798355037848689609364455642502152738403931191193133163225368494080 : Int) = (-7172808431044971313618515895725906313819178626795864768436051375832294342797643661616604753370526028071002837945562967706468153856066746954669203362554945953 : Int) * 615368412466060936979728233011386129113825584184107015113517070670484139384269627265183690971683883637269646874293913351604985006319795 * 867812218386194906546644954528430780937090408820037461828328853397043888728587212640545192542835779712320644277460462889638347251999106379131599522407383040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P02LogY) * q11EdgeS003G005082P02LogP6) / ((1 : Rat) - (q11EdgeS003G005082P02LogY ^ 2))))) = N3.frac (-7172808431044971313618515895725906313819178626795864768436051375832294342797643661616604753370526028071002837945562967706468153856066746954669203362554945953) (66821540815737007804091661498689170132155961479142884560781321711572379432101215373321979825798355037848689609364455642502152738403931191193133163225368494080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G005082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (66821540815737007804091661498689170132155961479142884560781321711572379432101215373321979825798355037848689609364455642502152738403931191193133163225368494080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6372598725866032390984693670147816670623394153513229805067188426167715018472787415821264250354609969887608490883298458337989114609139556044877353975808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7172808431044971313618515895725906313819178626795864768436051375832294342797643661616604753370526028071002837945562967706468153856066746954669203362554945953 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 66821540815737007804091661498689170132155961479142884560781321711572379432101215373321979825798355037848689609364455642502152738403931191193133163225368494080) * (6372598725866032390984693670147816670623394153513229805067188426167715018472787415821264250354609969887608490883298458337989114609139556044877353975808000000000000000000000 : Int) = (8150245361628900389103588695378850542687926486132738399103714283079839768774557706924689666034754026377068084940204198136481135003770577203065795012413547066461872391027247 : Int) * 66821540815737007804091661498689170132155961479142884560781321711572379432101215373321979825798355037848689609364455642502152738403931191193133163225368494080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P02LogY) * q11EdgeS003G005082P02LogP6) / ((1 : Rat) - (q11EdgeS003G005082P02LogY ^ 2))))) + ((q11EdgeS003G005082P02LogK : Rat) * L2.lo)) = N3.frac (8150245361628900389103588695378850542687926486132738399103714283079839768774557706924689666034754026377068084940204198136481135003770577203065795012413547066461872391027247) (6372598725866032390984693670147816670623394153513229805067188426167715018472787415821264250354609969887608490883298458337989114609139556044877353975808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (615368412466060936979728233011386129113825584184107015113517070670484139384269627265183690971683883637269646874293913351604985006319795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (867812218386194906546644954528430780937090408820037461828328853397043888728587212640545192542835779712320644277460462889638347251999106379131599522407383040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (66821540815737007804091661498689170132155961479142884560781321711572379432101215373321979825798355037848689609364455642502152738403931191193133163225368494080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-66055342083578614281992651214965603497342205767502938430693946698227268744598362266131948299170479273304974946864967739452562332292408 : Int) * 867812218386194906546644954528430780937090408820037461828328853397043888728587212640545192542835779712320644277460462889638347251999106379131599522407383040 + (52716241083231982703318329797138102323786532778953331877039595051109934214733162295896940002028879351378596009437096061552156722812309680293 : Int) * 615368412466060936979728233011386129113825584184107015113517070670484139384269627265183690971683883637269646874293913351604985006319795) * (66821540815737007804091661498689170132155961479142884560781321711572379432101215373321979825798355037848689609364455642502152738403931191193133163225368494080 : Int) = (-7172808431044963195317389078000570002796389867528106905310003417019185278700005790686735684463532459942242525498142855402682700543273267922533890266864180831 : Int) * 615368412466060936979728233011386129113825584184107015113517070670484139384269627265183690971683883637269646874293913351604985006319795 * 867812218386194906546644954528430780937090408820037461828328853397043888728587212640545192542835779712320644277460462889638347251999106379131599522407383040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P02LogY) * q11EdgeS003G005082P02LogP6) / ((1 : Rat) - (q11EdgeS003G005082P02LogY ^ 2))))) = N3.frac (-7172808431044963195317389078000570002796389867528106905310003417019185278700005790686735684463532459942242525498142855402682700543273267922533890266864180831) (66821540815737007804091661498689170132155961479142884560781321711572379432101215373321979825798355037848689609364455642502152738403931191193133163225368494080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (66821540815737007804091661498689170132155961479142884560781321711572379432101215373321979825798355037848689609364455642502152738403931191193133163225368494080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (987600859990 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (66821540815737007804091661498689170132155961479142884560781321711572379432101215373321979825798355037848689609364455642502152738403931191193133163225368494080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7172808431044963195317389078000570002796389867528106905310003417019185278700005790686735684463532459942242525498142855402682700543273267922533890266864180831 : Int) * 987600859990 + (1 : Int) * 66821540815737007804091661498689170132155961479142884560781321711572379432101215373321979825798355037848689609364455642502152738403931191193133163225368494080) * (66821540815737007804091661498689170132155961479142884560781321711572379432101215373321979825798355037848689609364455642502152738403931191193133163225368494080 : Int) = (-7172808430977302722830139914883231128537144529411705898064721254513540899920679066305496807639210568815050135295970883305183539431286038233888415122098118239 : Int) * 66821540815737007804091661498689170132155961479142884560781321711572379432101215373321979825798355037848689609364455642502152738403931191193133163225368494080 * 987600859990 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P02LogY) * q11EdgeS003G005082P02LogP6) / ((1 : Rat) - (q11EdgeS003G005082P02LogY ^ 2))))) + ((q11EdgeS003G005082P02LogUp - q11EdgeS003G005082P02LogDown) / q11EdgeS003G005082P02LogDown)) = N3.frac (-7172808430977302722830139914883231128537144529411705898064721254513540899920679066305496807639210568815050135295970883305183539431286038233888415122098118239) (66821540815737007804091661498689170132155961479142884560781321711572379432101215373321979825798355037848689609364455642502152738403931191193133163225368494080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G005082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (66821540815737007804091661498689170132155961479142884560781321711572379432101215373321979825798355037848689609364455642502152738403931191193133163225368494080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6372598725866032390984693670147816670623394153513229805067188426167715018472787415821264250354609969887608490883298458337989114609139556044877353975808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7172808430977302722830139914883231128537144529411705898064721254513540899920679066305496807639210568815050135295970883305183539431286038233888415122098118239 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 66821540815737007804091661498689170132155961479142884560781321711572379432101215373321979825798355037848689609364455642502152738403931191193133163225368494080) * (6372598725866032390984693670147816670623394153513229805067188426167715018472787415821264250354609969887608490883298458337989114609139556044877353975808000000000000000000000 : Int) = (8150245361635353768822561765759457117785031266366268177644863617441587435324099870652855550490961100542659960235956608498436967832627009164677074854529396570588065087260113 : Int) * 66821540815737007804091661498689170132155961479142884560781321711572379432101215373321979825798355037848689609364455642502152738403931191193133163225368494080 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P02LogY) * q11EdgeS003G005082P02LogP6) / ((1 : Rat) - (q11EdgeS003G005082P02LogY ^ 2))))) + ((q11EdgeS003G005082P02LogUp - q11EdgeS003G005082P02LogDown) / q11EdgeS003G005082P02LogDown)) + ((q11EdgeS003G005082P02LogK : Rat) * L2.hi)) = N3.frac (8150245361635353768822561765759457117785031266366268177644863617441587435324099870652855550490961100542659960235956608498436967832627009164677074854529396570588065087260113) (6372598725866032390984693670147816670623394153513229805067188426167715018472787415821264250354609969887608490883298458337989114609139556044877353975808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6372598725866032390984693670147816670623394153513229805067188426167715018472787415821264250354609969887608490883298458337989114609139556044877353975808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1406222159880 : Int) * 6372598725866032390984693670147816670623394153513229805067188426167715018472787415821264250354609969887608490883298458337989114609139556044877353975808000000000000000000000 ≤ (8150245361628900389103588695378850542687926486132738399103714283079839768774557706924689666034754026377068084940204198136481135003770577203065795012413547066461872391027247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2517945291710007083765131764323152540092781766532153672233354333456182234949583579629531159285597133243702416149950755118710748426206654166330233336442969699161525738012672 rfl
  have hInt115 : (8150245361628900389103588695378850542687926486132738399103714283079839768774557706924689666034754026377068084940204198136481135003770577203065795012413547066461872391027247 : Int) * 1099511627776 < ((1406222159880 : Int)+1) * 6372598725866032390984693670147816670623394153513229805067188426167715018472787415821264250354609969887608490883298458337989114609139556044877353975808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3854653434156025307219561905824664130530612386981076132833834092711532783523203836191733091069012836643906074733347703219278366182932901878547120639365030300838474261987327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P02LogY) * q11EdgeS003G005082P02LogP6) / ((1 : Rat) - (q11EdgeS003G005082P02LogY ^ 2))))) + ((q11EdgeS003G005082P02LogK : Rat) * L2.lo))) = N3.frac (1406222159880) 1099511627776 := root129_rdn_cert (1406222159880 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6372598725866032390984693670147816670623394153513229805067188426167715018472787415821264250354609969887608490883298458337989114609139556044877353975808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1406222159882 : Int)-1) * 6372598725866032390984693670147816670623394153513229805067188426167715018472787415821264250354609969887608490883298458337989114609139556044877353975808000000000000000000000 < (8150245361635353768822561765759457117785031266366268177644863617441587435324099870652855550490961100542659960235956608498436967832627009164677074854529396570588065087260113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3240912605308680738069785341441398048868463830966823089150232783345237004777572561203243611667266940269228061016239393454395964535678141088906847611467529651602324547698687 rfl
  have hInt119 : (8150245361635353768822561765759457117785031266366268177644863617441587435324099870652855550490961100542659960235956608498436967832627009164677074854529396570588065087260113 : Int) * 1099511627776 ≤ (1406222159882 : Int) * 6372598725866032390984693670147816670623394153513229805067188426167715018472787415821264250354609969887608490883298458337989114609139556044877353975808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3131686120557351652914908328706418621754930322546406715916955642822478013695214854618020638687343029618380429867059064883593150073461414955970506364340470348397675452301312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P02LogY) * q11EdgeS003G005082P02LogP6) / ((1 : Rat) - (q11EdgeS003G005082P02LogY ^ 2))))) + ((q11EdgeS003G005082P02LogUp - q11EdgeS003G005082P02LogDown) / q11EdgeS003G005082P02LogDown)) + ((q11EdgeS003G005082P02LogK : Rat) * L2.hi))) = N3.frac (1406222159882) 1099511627776 := root129_rup_cert (1406222159882 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G005082P02LogPositive.lo = N3.frac (175777769985) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G005082P02LogPositive.hi = N3.frac (703111079941) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1406222159880 : Int) * 137438953472 = (175777769985 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P02LogY) * q11EdgeS003G005082P02LogP6) / ((1 : Rat) - (q11EdgeS003G005082P02LogY ^ 2))))) + ((q11EdgeS003G005082P02LogK : Rat) * L2.lo))) = q11EdgeS003G005082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1406222159882 : Int) * 549755813888 = (703111079941 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G005082P02LogY * q11EdgeS003G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P02LogY) * q11EdgeS003G005082P02LogP6) / ((1 : Rat) - (q11EdgeS003G005082P02LogY ^ 2))))) + ((q11EdgeS003G005082P02LogUp - q11EdgeS003G005082P02LogDown) / q11EdgeS003G005082P02LogDown)) + ((q11EdgeS003G005082P02LogK : Rat) * L2.hi))) = q11EdgeS003G005082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G005082P02LogValue : QI := ⟨((175777769985 : Rat) / 137438953472), ((703111079941 : Rat) / 549755813888)⟩
theorem q11EdgeS003G005082P02LogValue_exact : logI q11EdgeS003G005082P02LogArgument = q11EdgeS003G005082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G005082P02LogArgument q11EdgeS003G005082P02LogK q11EdgeS003G005082P02LogPositive q11EdgeS003G005082P02LogValue q11EdgeS003G005082P02LogK_exact q11EdgeS003G005082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P02LogArgument = N3.frac (9150439916786909614869016365328282614121) (2546832302238645700942492969128025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2546832302238645700942492969128025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546832302238645700942492969128024999999 rfl
  have hInt7 : (0 : Int) * 2546832302238645700942492969128025000000 < (9150439916786909614869016365328282614121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9150439916786909614869016365328282614120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G005082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082P02LogPositive.lo = N3.frac (175777769985) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G005082P02LogPositive.hi = N3.frac (703111079941) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G005082P02LogValue.lo = N3.frac (175777769985) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G005082P02LogValue.hi = N3.frac (703111079941) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (175777769985 : Int) * 137438953472 = (175777769985 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G005082P02LogPositive.lo = q11EdgeS003G005082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (703111079941 : Int) * 549755813888 = (703111079941 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G005082P02LogPositive.hi = q11EdgeS003G005082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G005082P02AtanMagnitude : Rat := ((95016909228667562989 : Rat) / 11055626505000000000)
def q11EdgeS003G005082P02AtanReduced : Rat := ((11055626505000000000 : Rat) / 95016909228667562989)
def q11EdgeS003G005082P02AtanRatio : Rat := ((11055626505000000000 : Rat) / 95016909228667562989)
def q11EdgeS003G005082P02AtanDown : Rat := ((127932912081 : Rat) / 1099511627776)
def q11EdgeS003G005082P02AtanUp : Rat := ((63966456041 : Rat) / 549755813888)
def q11EdgeS003G005082P02AtanIndex : Nat := 0
theorem q11EdgeS003G005082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G005082P02AtanArgument = q11EdgeS003G005082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G005082P02AtanArgument = N3.frac (95016909228667562989) (11055626505000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt5 : (0 : Int) * 11055626505000000000 ≤ (95016909228667562989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95016909228667562989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G005082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G005082P02AtanMagnitude = N3.frac (95016909228667562989) (11055626505000000000) := rfl
  have hInt8 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (95016909228667562989 : Int) * 11055626505000000000 = (95016909228667562989 : Int) * 11055626505000000000 := rfl
  have hBridge11 : q11EdgeS003G005082P02AtanArgument = q11EdgeS003G005082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G005082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G005082P02AtanMagnitude = q11EdgeS003G005082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G005082P02AtanMagnitude = N3.frac (95016909228667562989) (11055626505000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt5 : (1 : Int) * 11055626505000000000 < (95016909228667562989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83961282723667562988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G005082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95016909228667562989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (95016909228667562989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11055626505000000000 * (95016909228667562989 : Int) = (11055626505000000000 : Int) * 1 * (95016909228667562989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G005082P02AtanMagnitude) = N3.frac (11055626505000000000) (95016909228667562989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G005082P02AtanReduced = N3.frac (11055626505000000000) (95016909228667562989) := rfl
  have hInt14 : (95016909228667562989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (95016909228667562989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11055626505000000000 : Int) * 95016909228667562989 = (11055626505000000000 : Int) * 95016909228667562989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G005082P02AtanMagnitude) = q11EdgeS003G005082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G005082P02AtanIndex_exact : atIdx q11EdgeS003G005082P02AtanReduced = q11EdgeS003G005082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G005082P02AtanReduced = N3.frac (11055626505000000000) (95016909228667562989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (95016909228667562989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95016909228667562988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11055626505000000000 : Int) * 8 < (1 : Int) * 95016909228667562989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6571897188667562988 rfl
  have hBridge13 : q11EdgeS003G005082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G005082P02AtanIndex]
theorem q11EdgeS003G005082P02AtanRatio_exact : (q11EdgeS003G005082P02AtanReduced - (q11EdgeS003G005082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G005082P02AtanReduced * ((q11EdgeS003G005082P02AtanIndex : Rat) / 4)) = q11EdgeS003G005082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G005082P02AtanReduced = N3.frac (11055626505000000000) (95016909228667562989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G005082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G005082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G005082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G005082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (95016909228667562989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95016909228667562989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11055626505000000000 : Int) * 1 - (0 : Int) * 95016909228667562989) * (95016909228667562989 : Int) = (11055626505000000000 : Int) * 95016909228667562989 * 1 := rfl
  have hBridge16 : (q11EdgeS003G005082P02AtanReduced - ((q11EdgeS003G005082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (11055626505000000000) (95016909228667562989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (95016909228667562989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11055626505000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 95016909228667562989 * 1 := rfl
  have hBridge22 : (q11EdgeS003G005082P02AtanReduced * ((q11EdgeS003G005082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G005082P02AtanReduced * ((q11EdgeS003G005082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (95016909228667562989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95016909228667562989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11055626505000000000 : Int) * 1 * (95016909228667562989 : Int) = (11055626505000000000 : Int) * 95016909228667562989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082P02AtanReduced - ((q11EdgeS003G005082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082P02AtanReduced * ((q11EdgeS003G005082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11055626505000000000) (95016909228667562989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G005082P02AtanRatio = N3.frac (11055626505000000000) (95016909228667562989) := rfl
  have hInt35 : (95016909228667562989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (95016909228667562989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11055626505000000000 : Int) * 95016909228667562989 = (11055626505000000000 : Int) * 95016909228667562989 := rfl
  have hBridge38 : ((q11EdgeS003G005082P02AtanReduced - ((q11EdgeS003G005082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082P02AtanReduced * ((q11EdgeS003G005082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G005082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G005082P02AtanDown_exact : rdn q11EdgeS003G005082P02AtanRatio = q11EdgeS003G005082P02AtanDown := by
  have hBridge1 : q11EdgeS003G005082P02AtanRatio = N3.frac (11055626505000000000) (95016909228667562989) := rfl
  have hInt2 : 0 < (95016909228667562989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (127932912081 : Int) * 95016909228667562989 ≤ (11055626505000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36554942231733429891 rfl
  have hInt4 : (11055626505000000000 : Int) * 1099511627776 < ((127932912081 : Int)+1) * 95016909228667562989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58461966996934133097 rfl
  have hBridge5 : (rdn q11EdgeS003G005082P02AtanRatio) = N3.frac (127932912081) 1099511627776 := root129_rdn_cert (127932912081 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082P02AtanDown = N3.frac (127932912081) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127932912081 : Int) * 1099511627776 = (127932912081 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G005082P02AtanRatio) = q11EdgeS003G005082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G005082P02AtanUp_exact : rup q11EdgeS003G005082P02AtanRatio = q11EdgeS003G005082P02AtanUp := by
  have hBridge1 : q11EdgeS003G005082P02AtanRatio = N3.frac (11055626505000000000) (95016909228667562989) := rfl
  have hInt2 : 0 < (95016909228667562989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((127932912082 : Int)-1) * 95016909228667562989 < (11055626505000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36554942231733429890 rfl
  have hInt4 : (11055626505000000000 : Int) * 1099511627776 ≤ (127932912082 : Int) * 95016909228667562989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58461966996934133098 rfl
  have hBridge5 : (rup q11EdgeS003G005082P02AtanRatio) = N3.frac (127932912082) 1099511627776 := root129_rup_cert (127932912082 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082P02AtanUp = N3.frac (63966456041) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127932912082 : Int) * 549755813888 = (63966456041 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G005082P02AtanRatio) = q11EdgeS003G005082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G005082P02AtanH0 : Rat := ((989715849504114554459305542715583572416332609425845848442235677203026855648204406158633653624537584315257476397818984760957 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G005082P02AtanH1 : Rat := ((815738947818103366192406939061573068844992351519946071870595078877600598019895843980918589078785769 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G005082P02AtanH2 : Rat := ((134745315455395526775537994714319464726295898618319683924511832274488290877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G005082P02AtanH3 : Rat := ((15909110475945970447849971713319147401516073266375 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G005082P02AtanH4 : Rat := ((13150882545819197040012887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G005082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082P02AtanP1 : Rat := ((16366829993524875750561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G005082P02AtanP2 : Rat := ((267873124036945484403035817305672973091814721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G005082P02AtanP3 : Rat := ((4384233880947088701267531926351640008683876292976505561450423808481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G005082P02AtanP4 : Rat := ((71756010581312780650833927748902727290769894191360752594533018660513400474901008992307841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G005082P02AtanP5 : Rat := ((1174418426197918373581428392807544545759841300443522393348488606821692753945764267609128719304888901320440448801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G005082P02AtanP6 : Rat := ((19221506722844371143821601839053670169551067448498305022645727149747464399850796919336584437965049679184616293683872532928528567527361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G005082P02AtanH6_exact : hsum (-q11EdgeS003G005082P02AtanDown ^ 2) 6 0 = q11EdgeS003G005082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G005082P02AtanDown = N3.frac (127932912081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127932912081 : Int) * (127932912081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16366829993524875750561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P02AtanDown ^ 2) = (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) := pow_two q11EdgeS003G005082P02AtanDown
  have hBridge8 : (q11EdgeS003G005082P02AtanDown ^ 2) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P02AtanDown ^ 2)) = N3.frac (-16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G005082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G005082P02AtanH5_exact : hsum (-q11EdgeS003G005082P02AtanDown ^ 2) 5 1 = q11EdgeS003G005082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G005082P02AtanDown = N3.frac (127932912081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127932912081 : Int) * (127932912081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16366829993524875750561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P02AtanDown ^ 2) = (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) := pow_two q11EdgeS003G005082P02AtanDown
  have hBridge8 : (q11EdgeS003G005082P02AtanDown ^ 2) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P02AtanDown ^ 2)) = N3.frac (-16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16366829993524875750561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P02AtanDown ^ 2)) * q11EdgeS003G005082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082P02AtanDown ^ 2)) * q11EdgeS003G005082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082P02AtanDown ^ 2)) * q11EdgeS003G005082P02AtanH6)) = q11EdgeS003G005082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P02AtanDown ^ 2) 5 0 q11EdgeS003G005082P02AtanH6 q11EdgeS003G005082P02AtanH5 q11EdgeS003G005082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b93521f5fe3374a5 : q11EdgeS003G005082P02AtanH4 = N3.frac (13150882545819197040012887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G005082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P02AtanH4_exact : hsum (-q11EdgeS003G005082P02AtanDown ^ 2) 4 2 = q11EdgeS003G005082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G005082P02AtanDown = N3.frac (127932912081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127932912081 : Int) * (127932912081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16366829993524875750561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P02AtanDown ^ 2) = (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) := pow_two q11EdgeS003G005082P02AtanDown
  have hBridge8 : (q11EdgeS003G005082P02AtanDown ^ 2) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P02AtanDown ^ 2)) = N3.frac (-16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P02AtanH4 = N3.frac (13150882545819197040012887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b93521f5fe3374a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16366829993524875750561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16366829993524875750561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P02AtanDown ^ 2)) * q11EdgeS003G005082P02AtanH5) = N3.frac (-16366829993524875750561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16366829993524875750561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13150882545819197040012887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082P02AtanDown ^ 2)) * q11EdgeS003G005082P02AtanH5)) = N3.frac (13150882545819197040012887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13150882545819197040012887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13150882545819197040012887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082P02AtanDown ^ 2)) * q11EdgeS003G005082P02AtanH5)) = q11EdgeS003G005082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P02AtanDown ^ 2) 4 1 q11EdgeS003G005082P02AtanH5 q11EdgeS003G005082P02AtanH4 q11EdgeS003G005082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_25d89131a0f4dcc5 : q11EdgeS003G005082P02AtanH3 = N3.frac (15909110475945970447849971713319147401516073266375) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G005082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P02AtanH3_exact : hsum (-q11EdgeS003G005082P02AtanDown ^ 2) 3 3 = q11EdgeS003G005082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G005082P02AtanDown = N3.frac (127932912081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127932912081 : Int) * (127932912081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16366829993524875750561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P02AtanDown ^ 2) = (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) := pow_two q11EdgeS003G005082P02AtanDown
  have hBridge8 : (q11EdgeS003G005082P02AtanDown ^ 2) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P02AtanDown ^ 2)) = N3.frac (-16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P02AtanH3 = N3.frac (15909110475945970447849971713319147401516073266375) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_25d89131a0f4dcc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P02AtanH4 = N3.frac (13150882545819197040012887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b93521f5fe3374a5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16366829993524875750561 : Int) * (13150882545819197040012887 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-23915362099137378912937349508566544957026386623 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P02AtanDown ^ 2)) * q11EdgeS003G005082P02AtanH4) = N3.frac (-23915362099137378912937349508566544957026386623) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-23915362099137378912937349508566544957026386623 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15909110475945970447849971713319147401516073266375 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082P02AtanDown ^ 2)) * q11EdgeS003G005082P02AtanH4)) = N3.frac (15909110475945970447849971713319147401516073266375) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15909110475945970447849971713319147401516073266375 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15909110475945970447849971713319147401516073266375 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082P02AtanDown ^ 2)) * q11EdgeS003G005082P02AtanH4)) = q11EdgeS003G005082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P02AtanDown ^ 2) 3 2 q11EdgeS003G005082P02AtanH4 q11EdgeS003G005082P02AtanH3 q11EdgeS003G005082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cf59ad6849dc0385 : q11EdgeS003G005082P02AtanH2 = N3.frac (134745315455395526775537994714319464726295898618319683924511832274488290877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G005082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P02AtanH2_exact : hsum (-q11EdgeS003G005082P02AtanDown ^ 2) 2 4 = q11EdgeS003G005082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G005082P02AtanDown = N3.frac (127932912081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127932912081 : Int) * (127932912081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16366829993524875750561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P02AtanDown ^ 2) = (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) := pow_two q11EdgeS003G005082P02AtanDown
  have hBridge8 : (q11EdgeS003G005082P02AtanDown ^ 2) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P02AtanDown ^ 2)) = N3.frac (-16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P02AtanH2 = N3.frac (134745315455395526775537994714319464726295898618319683924511832274488290877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf59ad6849dc0385
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P02AtanH3 = N3.frac (15909110475945970447849971713319147401516073266375) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_25d89131a0f4dcc5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-16366829993524875750561 : Int) * (15909110475945970447849971713319147401516073266375 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-260381706508013320475182568577052198484072288220595170170369045008686375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P02AtanDown ^ 2)) * q11EdgeS003G005082P02AtanH3) = N3.frac (-260381706508013320475182568577052198484072288220595170170369045008686375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-260381706508013320475182568577052198484072288220595170170369045008686375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134745315455395526775537994714319464726295898618319683924511832274488290877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082P02AtanDown ^ 2)) * q11EdgeS003G005082P02AtanH3)) = N3.frac (134745315455395526775537994714319464726295898618319683924511832274488290877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134745315455395526775537994714319464726295898618319683924511832274488290877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134745315455395526775537994714319464726295898618319683924511832274488290877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082P02AtanDown ^ 2)) * q11EdgeS003G005082P02AtanH3)) = q11EdgeS003G005082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P02AtanDown ^ 2) 2 3 q11EdgeS003G005082P02AtanH3 q11EdgeS003G005082P02AtanH2 q11EdgeS003G005082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1a6079ebbf020f84 : q11EdgeS003G005082P02AtanH1 = N3.frac (815738947818103366192406939061573068844992351519946071870595078877600598019895843980918589078785769) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G005082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P02AtanH1_exact : hsum (-q11EdgeS003G005082P02AtanDown ^ 2) 1 5 = q11EdgeS003G005082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G005082P02AtanDown = N3.frac (127932912081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127932912081 : Int) * (127932912081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16366829993524875750561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P02AtanDown ^ 2) = (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) := pow_two q11EdgeS003G005082P02AtanDown
  have hBridge8 : (q11EdgeS003G005082P02AtanDown ^ 2) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P02AtanDown ^ 2)) = N3.frac (-16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P02AtanH1 = N3.frac (815738947818103366192406939061573068844992351519946071870595078877600598019895843980918589078785769) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1a6079ebbf020f84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P02AtanH2 = N3.frac (134745315455395526775537994714319464726295898618319683924511832274488290877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf59ad6849dc0385
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-16366829993524875750561 : Int) * (134745315455395526775537994714319464726295898618319683924511832274488290877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2205353670482338509892139271234831759016296529121748186338646711317998801883589259307271463931997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P02AtanDown ^ 2)) * q11EdgeS003G005082P02AtanH2) = N3.frac (-2205353670482338509892139271234831759016296529121748186338646711317998801883589259307271463931997) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2205353670482338509892139271234831759016296529121748186338646711317998801883589259307271463931997 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (815738947818103366192406939061573068844992351519946071870595078877600598019895843980918589078785769 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082P02AtanDown ^ 2)) * q11EdgeS003G005082P02AtanH2)) = N3.frac (815738947818103366192406939061573068844992351519946071870595078877600598019895843980918589078785769) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (815738947818103366192406939061573068844992351519946071870595078877600598019895843980918589078785769 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (815738947818103366192406939061573068844992351519946071870595078877600598019895843980918589078785769 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082P02AtanDown ^ 2)) * q11EdgeS003G005082P02AtanH2)) = q11EdgeS003G005082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P02AtanDown ^ 2) 1 4 q11EdgeS003G005082P02AtanH2 q11EdgeS003G005082P02AtanH1 q11EdgeS003G005082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_de63e16bc8e74a94 : q11EdgeS003G005082P02AtanH0 = N3.frac (989715849504114554459305542715583572416332609425845848442235677203026855648204406158633653624537584315257476397818984760957) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G005082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P02AtanH0_exact : hsum (-q11EdgeS003G005082P02AtanDown ^ 2) 0 6 = q11EdgeS003G005082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G005082P02AtanDown = N3.frac (127932912081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127932912081 : Int) * (127932912081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16366829993524875750561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P02AtanDown ^ 2) = (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) := pow_two q11EdgeS003G005082P02AtanDown
  have hBridge8 : (q11EdgeS003G005082P02AtanDown ^ 2) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P02AtanDown ^ 2)) = N3.frac (-16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P02AtanH0 = N3.frac (989715849504114554459305542715583572416332609425845848442235677203026855648204406158633653624537584315257476397818984760957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de63e16bc8e74a94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P02AtanH1 = N3.frac (815738947818103366192406939061573068844992351519946071870595078877600598019895843980918589078785769) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1a6079ebbf020f84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-16366829993524875750561 : Int) * (815738947818103366192406939061573068844992351519946071870595078877600598019895843980918589078785769 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4450353559345252558223338505575999200604120813405203997568175065122478828279453773779807388315480787565244811688800188803 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P02AtanDown ^ 2)) * q11EdgeS003G005082P02AtanH1) = N3.frac (-4450353559345252558223338505575999200604120813405203997568175065122478828279453773779807388315480787565244811688800188803) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4450353559345252558223338505575999200604120813405203997568175065122478828279453773779807388315480787565244811688800188803 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989715849504114554459305542715583572416332609425845848442235677203026855648204406158633653624537584315257476397818984760957 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082P02AtanDown ^ 2)) * q11EdgeS003G005082P02AtanH1)) = N3.frac (989715849504114554459305542715583572416332609425845848442235677203026855648204406158633653624537584315257476397818984760957) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989715849504114554459305542715583572416332609425845848442235677203026855648204406158633653624537584315257476397818984760957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989715849504114554459305542715583572416332609425845848442235677203026855648204406158633653624537584315257476397818984760957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082P02AtanDown ^ 2)) * q11EdgeS003G005082P02AtanH1)) = q11EdgeS003G005082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P02AtanDown ^ 2) 0 5 q11EdgeS003G005082P02AtanH1 q11EdgeS003G005082P02AtanH0 q11EdgeS003G005082P02AtanH1_exact hBridge33
theorem q11EdgeS003G005082P02AtanP0_exact : (q11EdgeS003G005082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G005082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G005082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1cf168ba59600f99 : q11EdgeS003G005082P02AtanP1 = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G005082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P02AtanP1_exact : (q11EdgeS003G005082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G005082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G005082P02AtanP1 = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1cf168ba59600f99
  have hBridge2 : q11EdgeS003G005082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082P02AtanDown = N3.frac (127932912081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127932912081 : Int) * (127932912081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16366829993524875750561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P02AtanDown ^ 2) = (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) := pow_two q11EdgeS003G005082P02AtanDown
  have hBridge10 : (q11EdgeS003G005082P02AtanDown ^ 2) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16366829993524875750561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16366829993524875750561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P02AtanP0 * (q11EdgeS003G005082P02AtanDown ^ 2)) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16366829993524875750561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16366829993524875750561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P02AtanP0 * (q11EdgeS003G005082P02AtanDown ^ 2)) = q11EdgeS003G005082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P02AtanDown ^ 2) 0 q11EdgeS003G005082P02AtanP0 q11EdgeS003G005082P02AtanP1 q11EdgeS003G005082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c1d5bc3e53688d3d : q11EdgeS003G005082P02AtanP2 = N3.frac (267873124036945484403035817305672973091814721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G005082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P02AtanP2_exact : (q11EdgeS003G005082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G005082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G005082P02AtanP2 = N3.frac (267873124036945484403035817305672973091814721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c1d5bc3e53688d3d
  have hBridge2 : q11EdgeS003G005082P02AtanP1 = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1cf168ba59600f99
  have hBridge3 : q11EdgeS003G005082P02AtanDown = N3.frac (127932912081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127932912081 : Int) * (127932912081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16366829993524875750561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P02AtanDown ^ 2) = (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) := pow_two q11EdgeS003G005082P02AtanDown
  have hBridge10 : (q11EdgeS003G005082P02AtanDown ^ 2) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16366829993524875750561 : Int) * (16366829993524875750561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (267873124036945484403035817305672973091814721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P02AtanP1 * (q11EdgeS003G005082P02AtanDown ^ 2)) = N3.frac (267873124036945484403035817305672973091814721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (267873124036945484403035817305672973091814721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (267873124036945484403035817305672973091814721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P02AtanP1 * (q11EdgeS003G005082P02AtanDown ^ 2)) = q11EdgeS003G005082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P02AtanDown ^ 2) 1 q11EdgeS003G005082P02AtanP1 q11EdgeS003G005082P02AtanP2 q11EdgeS003G005082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_26ae290914c871b5 : q11EdgeS003G005082P02AtanP3 = N3.frac (4384233880947088701267531926351640008683876292976505561450423808481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G005082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P02AtanP3_exact : (q11EdgeS003G005082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G005082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G005082P02AtanP3 = N3.frac (4384233880947088701267531926351640008683876292976505561450423808481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_26ae290914c871b5
  have hBridge2 : q11EdgeS003G005082P02AtanP2 = N3.frac (267873124036945484403035817305672973091814721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c1d5bc3e53688d3d
  have hBridge3 : q11EdgeS003G005082P02AtanDown = N3.frac (127932912081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127932912081 : Int) * (127932912081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16366829993524875750561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P02AtanDown ^ 2) = (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) := pow_two q11EdgeS003G005082P02AtanDown
  have hBridge10 : (q11EdgeS003G005082P02AtanDown ^ 2) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (267873124036945484403035817305672973091814721 : Int) * (16366829993524875750561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4384233880947088701267531926351640008683876292976505561450423808481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P02AtanP2 * (q11EdgeS003G005082P02AtanDown ^ 2)) = N3.frac (4384233880947088701267531926351640008683876292976505561450423808481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4384233880947088701267531926351640008683876292976505561450423808481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4384233880947088701267531926351640008683876292976505561450423808481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P02AtanP2 * (q11EdgeS003G005082P02AtanDown ^ 2)) = q11EdgeS003G005082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P02AtanDown ^ 2) 2 q11EdgeS003G005082P02AtanP2 q11EdgeS003G005082P02AtanP3 q11EdgeS003G005082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_206b1be38d39a3e9 : q11EdgeS003G005082P02AtanP4 = N3.frac (71756010581312780650833927748902727290769894191360752594533018660513400474901008992307841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G005082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P02AtanP4_exact : (q11EdgeS003G005082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G005082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G005082P02AtanP4 = N3.frac (71756010581312780650833927748902727290769894191360752594533018660513400474901008992307841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_206b1be38d39a3e9
  have hBridge2 : q11EdgeS003G005082P02AtanP3 = N3.frac (4384233880947088701267531926351640008683876292976505561450423808481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_26ae290914c871b5
  have hBridge3 : q11EdgeS003G005082P02AtanDown = N3.frac (127932912081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127932912081 : Int) * (127932912081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16366829993524875750561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P02AtanDown ^ 2) = (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) := pow_two q11EdgeS003G005082P02AtanDown
  have hBridge10 : (q11EdgeS003G005082P02AtanDown ^ 2) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4384233880947088701267531926351640008683876292976505561450423808481 : Int) * (16366829993524875750561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (71756010581312780650833927748902727290769894191360752594533018660513400474901008992307841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P02AtanP3 * (q11EdgeS003G005082P02AtanDown ^ 2)) = N3.frac (71756010581312780650833927748902727290769894191360752594533018660513400474901008992307841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71756010581312780650833927748902727290769894191360752594533018660513400474901008992307841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (71756010581312780650833927748902727290769894191360752594533018660513400474901008992307841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P02AtanP3 * (q11EdgeS003G005082P02AtanDown ^ 2)) = q11EdgeS003G005082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P02AtanDown ^ 2) 3 q11EdgeS003G005082P02AtanP3 q11EdgeS003G005082P02AtanP4 q11EdgeS003G005082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_85474e39cb79f5b1 : q11EdgeS003G005082P02AtanP5 = N3.frac (1174418426197918373581428392807544545759841300443522393348488606821692753945764267609128719304888901320440448801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G005082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P02AtanP5_exact : (q11EdgeS003G005082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G005082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G005082P02AtanP5 = N3.frac (1174418426197918373581428392807544545759841300443522393348488606821692753945764267609128719304888901320440448801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_85474e39cb79f5b1
  have hBridge2 : q11EdgeS003G005082P02AtanP4 = N3.frac (71756010581312780650833927748902727290769894191360752594533018660513400474901008992307841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_206b1be38d39a3e9
  have hBridge3 : q11EdgeS003G005082P02AtanDown = N3.frac (127932912081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127932912081 : Int) * (127932912081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16366829993524875750561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P02AtanDown ^ 2) = (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) := pow_two q11EdgeS003G005082P02AtanDown
  have hBridge10 : (q11EdgeS003G005082P02AtanDown ^ 2) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71756010581312780650833927748902727290769894191360752594533018660513400474901008992307841 : Int) * (16366829993524875750561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1174418426197918373581428392807544545759841300443522393348488606821692753945764267609128719304888901320440448801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P02AtanP4 * (q11EdgeS003G005082P02AtanDown ^ 2)) = N3.frac (1174418426197918373581428392807544545759841300443522393348488606821692753945764267609128719304888901320440448801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1174418426197918373581428392807544545759841300443522393348488606821692753945764267609128719304888901320440448801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1174418426197918373581428392807544545759841300443522393348488606821692753945764267609128719304888901320440448801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P02AtanP4 * (q11EdgeS003G005082P02AtanDown ^ 2)) = q11EdgeS003G005082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P02AtanDown ^ 2) 4 q11EdgeS003G005082P02AtanP4 q11EdgeS003G005082P02AtanP5 q11EdgeS003G005082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c1fd41923801e27b : q11EdgeS003G005082P02AtanP6 = N3.frac (19221506722844371143821601839053670169551067448498305022645727149747464399850796919336584437965049679184616293683872532928528567527361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G005082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P02AtanP6_exact : (q11EdgeS003G005082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G005082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G005082P02AtanP6 = N3.frac (19221506722844371143821601839053670169551067448498305022645727149747464399850796919336584437965049679184616293683872532928528567527361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c1fd41923801e27b
  have hBridge2 : q11EdgeS003G005082P02AtanP5 = N3.frac (1174418426197918373581428392807544545759841300443522393348488606821692753945764267609128719304888901320440448801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_85474e39cb79f5b1
  have hBridge3 : q11EdgeS003G005082P02AtanDown = N3.frac (127932912081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127932912081 : Int) * (127932912081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16366829993524875750561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P02AtanDown ^ 2) = (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanDown) := pow_two q11EdgeS003G005082P02AtanDown
  have hBridge10 : (q11EdgeS003G005082P02AtanDown ^ 2) = N3.frac (16366829993524875750561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1174418426197918373581428392807544545759841300443522393348488606821692753945764267609128719304888901320440448801 : Int) * (16366829993524875750561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (19221506722844371143821601839053670169551067448498305022645727149747464399850796919336584437965049679184616293683872532928528567527361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P02AtanP5 * (q11EdgeS003G005082P02AtanDown ^ 2)) = N3.frac (19221506722844371143821601839053670169551067448498305022645727149747464399850796919336584437965049679184616293683872532928528567527361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19221506722844371143821601839053670169551067448498305022645727149747464399850796919336584437965049679184616293683872532928528567527361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (19221506722844371143821601839053670169551067448498305022645727149747464399850796919336584437965049679184616293683872532928528567527361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P02AtanP5 * (q11EdgeS003G005082P02AtanDown ^ 2)) = q11EdgeS003G005082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P02AtanDown ^ 2) 5 q11EdgeS003G005082P02AtanP5 q11EdgeS003G005082P02AtanP6 q11EdgeS003G005082P02AtanP5_exact hBridge19
def q11EdgeS003G005082P02AtanSeries : QI := ⟨((153070839473531403266876066097469785267268923353280458927629937310217510336064175292017413861165338140953025802481469983168479930256777257507382092782474029547 : Rat) / (385 * 2 ^ 520)), ((153070839474878928671349358453720697281024420507569976350082789255759326959720204715693982691256689847357604206328126469688070386539164904410704586833758066197 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS003G005082P02AtanShifted : QI := ⟨((153070839473531403266876066097469785267268923353280458927629937310217510336064175292017413861165338140953025802481469983168479930256777257507382092782474029547 : Rat) / (385 * 2 ^ 520)), ((153070839474878928671349358453720697281024420507569976350082789255759326959720204715693982691256689847357604206328126469688070386539164904410704586833758066197 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS003G005082P02AtanPositive : QI := ⟨((36672495997512215122628086543326183700863522297073291059751218170884421062693883333307416203046707101574774962667295222207338522735654084771301401807170728203690265089923071 : Rat) / (7343292236328125 * 2 ^ 520)), ((36672495997537917130133134534203843000035457887310057081366717351142785703505769176644335112960944994804689476407516369662272417007441498802598177768112258551888249827895297 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS003G005082P02AtanValue : QI := ⟨((799874300865 : Rat) / 549755813888), ((399937150433 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_6d6c72797839fd33 : q11EdgeS003G005082P02AtanSeries.lo = N3.frac (153070839473531403266876066097469785267268923353280458927629937310217510336064175292017413861165338140953025802481469983168479930256777257507382092782474029547) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c710d2a29d6bde9 : q11EdgeS003G005082P02AtanSeries.hi = N3.frac (153070839474878928671349358453720697281024420507569976350082789255759326959720204715693982691256689847357604206328126469688070386539164904410704586833758066197) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P02AtanSeries_exact : atser q11EdgeS003G005082P02AtanRatio = q11EdgeS003G005082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G005082P02AtanRatio q11EdgeS003G005082P02AtanDown q11EdgeS003G005082P02AtanUp q11EdgeS003G005082P02AtanH0 q11EdgeS003G005082P02AtanP6 q11EdgeS003G005082P02AtanSeries
    q11EdgeS003G005082P02AtanDown_exact q11EdgeS003G005082P02AtanUp_exact q11EdgeS003G005082P02AtanH0_exact q11EdgeS003G005082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P02AtanDown = N3.frac (127932912081) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G005082P02AtanUp = N3.frac (63966456041) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G005082P02AtanH0 = N3.frac (989715849504114554459305542715583572416332609425845848442235677203026855648204406158633653624537584315257476397818984760957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de63e16bc8e74a94
  have hBridge7 : q11EdgeS003G005082P02AtanP6 = N3.frac (19221506722844371143821601839053670169551067448498305022645727149747464399850796919336584437965049679184616293683872532928528567527361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c1fd41923801e27b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (127932912081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127932912081 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G005082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (127932912081 : Int) * (989715849504114554459305542715583572416332609425845848442235677203026855648204406158633653624537584315257476397818984760957 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (126617230759782114743394822488548743158546576450130048817819387698696330710723612558609294148235773758483959314880108757576190682421517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanH0) = N3.frac (126617230759782114743394822488548743158546576450130048817819387698696330710723612558609294148235773758483959314880108757576190682421517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (127932912081 : Int) * (19221506722844371143821601839053670169551067448498305022645727149747464399850796919336584437965049679184616293683872532928528567527361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2459063329637999367788262394424241098041549075128434651939656525458957084418789431799272905749015499157922772067578940362756222686174746374948241 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanP6) = N3.frac (2459063329637999367788262394424241098041549075128434651939656525458957084418789431799272905749015499157922772067578940362756222686174746374948241) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2459063329637999367788262394424241098041549075128434651939656525458957084418789431799272905749015499157922772067578940362756222686174746374948241 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (189158717664461489829866338032633930618580698086802665533819732727612083416829956292251761980693499935224828620582995412519709437398057413457557 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanP6) / (13 : Rat)) = N3.frac (189158717664461489829866338032633930618580698086802665533819732727612083416829956292251761980693499935224828620582995412519709437398057413457557) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((126617230759782114743394822488548743158546576450130048817819387698696330710723612558609294148235773758483959314880108757576190682421517 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (189158717664461489829866338032633930618580698086802665533819732727612083416829956292251761980693499935224828620582995412519709437398057413457557 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (153070839473531403266876066097469785267268923353280458927629937310217510336064175292017413861165338140953025802481469983168479930256777257507382092782474029547 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanH0) - ((q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanP6) / (13 : Rat))) = N3.frac (153070839473531403266876066097469785267268923353280458927629937310217510336064175292017413861165338140953025802481469983168479930256777257507382092782474029547) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((126617230759782114743394822488548743158546576450130048817819387698696330710723612558609294148235773758483959314880108757576190682421517 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (189158717664461489829866338032633930618580698086802665533819732727612083416829956292251761980693499935224828620582995412519709437398057413457557 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (153070839473677055479477701444638782347554051479856766065156775362678551530264436596248372927510371997678159797431593101206328836724417433774178596990836348437 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanH0) + ((q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanP6) / (13 : Rat))) = N3.frac (153070839473677055479477701444638782347554051479856766065156775362678551530264436596248372927510371997678159797431593101206328836724417433774178596990836348437) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((63966456041 : Int) * 1099511627776 - (127932912081 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G005082P02AtanUp - q11EdgeS003G005082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((153070839473677055479477701444638782347554051479856766065156775362678551530264436596248372927510371997678159797431593101206328836724417433774178596990836348437 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (153070839474878928671349358453720697281024420507569976350082789255759326959720204715693982691256689847357604206328126469688070386539164904410704586833758066197 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanH0) + ((q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G005082P02AtanUp - q11EdgeS003G005082P02AtanDown)) = N3.frac (153070839474878928671349358453720697281024420507569976350082789255759326959720204715693982691256689847357604206328126469688070386539164904410704586833758066197) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G005082P02AtanSeries.lo = N3.frac (153070839473531403266876066097469785267268923353280458927629937310217510336064175292017413861165338140953025802481469983168479930256777257507382092782474029547) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d6c72797839fd33
  have hBridge52 : q11EdgeS003G005082P02AtanSeries.hi = N3.frac (153070839474878928671349358453720697281024420507569976350082789255759326959720204715693982691256689847357604206328126469688070386539164904410704586833758066197) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c710d2a29d6bde9
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (153070839473531403266876066097469785267268923353280458927629937310217510336064175292017413861165338140953025802481469983168479930256777257507382092782474029547 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (153070839473531403266876066097469785267268923353280458927629937310217510336064175292017413861165338140953025802481469983168479930256777257507382092782474029547 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanH0) - ((q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanP6) / (13 : Rat))) = q11EdgeS003G005082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (153070839474878928671349358453720697281024420507569976350082789255759326959720204715693982691256689847357604206328126469688070386539164904410704586833758066197 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (153070839474878928671349358453720697281024420507569976350082789255759326959720204715693982691256689847357604206328126469688070386539164904410704586833758066197 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanH0) + ((q11EdgeS003G005082P02AtanDown * q11EdgeS003G005082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G005082P02AtanUp - q11EdgeS003G005082P02AtanDown)) = q11EdgeS003G005082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d6787d2094ce820a : q11EdgeS003G005082P02AtanShifted.lo = N3.frac (153070839473531403266876066097469785267268923353280458927629937310217510336064175292017413861165338140953025802481469983168479930256777257507382092782474029547) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ffc4fd8b45b1f8c : q11EdgeS003G005082P02AtanShifted.hi = N3.frac (153070839474878928671349358453720697281024420507569976350082789255759326959720204715693982691256689847357604206328126469688070386539164904410704586833758066197) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P02AtanShifted_exact : atanS q11EdgeS003G005082P02AtanReduced = q11EdgeS003G005082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G005082P02AtanReduced q11EdgeS003G005082P02AtanRatio q11EdgeS003G005082P02AtanIndex q11EdgeS003G005082P02AtanSeries q11EdgeS003G005082P02AtanShifted
    q11EdgeS003G005082P02AtanIndex_exact q11EdgeS003G005082P02AtanRatio_exact q11EdgeS003G005082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P02AtanSeries.lo = N3.frac (153070839473531403266876066097469785267268923353280458927629937310217510336064175292017413861165338140953025802481469983168479930256777257507382092782474029547) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d6c72797839fd33
  have hBridge5 : q11EdgeS003G005082P02AtanSeries.hi = N3.frac (153070839474878928671349358453720697281024420507569976350082789255759326959720204715693982691256689847357604206328126469688070386539164904410704586833758066197) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c710d2a29d6bde9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (153070839473531403266876066097469785267268923353280458927629937310217510336064175292017413861165338140953025802481469983168479930256777257507382092782474029547 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (153070839473531403266876066097469785267268923353280458927629937310217510336064175292017413861165338140953025802481469983168479930256777257507382092782474029547 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G005082P02AtanSeries.lo) = N3.frac (153070839473531403266876066097469785267268923353280458927629937310217510336064175292017413861165338140953025802481469983168479930256777257507382092782474029547) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (153070839474878928671349358453720697281024420507569976350082789255759326959720204715693982691256689847357604206328126469688070386539164904410704586833758066197 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (153070839474878928671349358453720697281024420507569976350082789255759326959720204715693982691256689847357604206328126469688070386539164904410704586833758066197 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G005082P02AtanSeries.hi) = N3.frac (153070839474878928671349358453720697281024420507569976350082789255759326959720204715693982691256689847357604206328126469688070386539164904410704586833758066197) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G005082P02AtanShifted.lo = N3.frac (153070839473531403266876066097469785267268923353280458927629937310217510336064175292017413861165338140953025802481469983168479930256777257507382092782474029547) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6787d2094ce820a
  have hBridge17 : q11EdgeS003G005082P02AtanShifted.hi = N3.frac (153070839474878928671349358453720697281024420507569976350082789255759326959720204715693982691256689847357604206328126469688070386539164904410704586833758066197) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ffc4fd8b45b1f8c
  have hInt18 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (153070839473531403266876066097469785267268923353280458927629937310217510336064175292017413861165338140953025802481469983168479930256777257507382092782474029547 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (153070839473531403266876066097469785267268923353280458927629937310217510336064175292017413861165338140953025802481469983168479930256777257507382092782474029547 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G005082P02AtanSeries.lo) = q11EdgeS003G005082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (153070839474878928671349358453720697281024420507569976350082789255759326959720204715693982691256689847357604206328126469688070386539164904410704586833758066197 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (153070839474878928671349358453720697281024420507569976350082789255759326959720204715693982691256689847357604206328126469688070386539164904410704586833758066197 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G005082P02AtanSeries.hi) = q11EdgeS003G005082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G005082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dcaedffa9a588766 : q11EdgeS003G005082P02AtanPositive.lo = N3.frac (36672495997512215122628086543326183700863522297073291059751218170884421062693883333307416203046707101574774962667295222207338522735654084771301401807170728203690265089923071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1dcdee59cfd0e97b : q11EdgeS003G005082P02AtanPositive.hi = N3.frac (36672495997537917130133134534203843000035457887310057081366717351142785703505769176644335112960944994804689476407516369662272417007441498802598177768112258551888249827895297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P02AtanPositive_exact : atanP q11EdgeS003G005082P02AtanMagnitude = q11EdgeS003G005082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G005082P02AtanMagnitude q11EdgeS003G005082P02AtanReduced q11EdgeS003G005082P02AtanShifted q11EdgeS003G005082P02AtanPositive
    q11EdgeS003G005082P02AtanReduced_exact q11EdgeS003G005082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P02AtanMagnitude = N3.frac (95016909228667562989) (11055626505000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt7 : (1 : Int) * 11055626505000000000 < (95016909228667562989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83961282723667562988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G005082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G005082P02AtanShifted.lo = N3.frac (153070839473531403266876066097469785267268923353280458927629937310217510336064175292017413861165338140953025802481469983168479930256777257507382092782474029547) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6787d2094ce820a
  have hBridge24 : q11EdgeS003G005082P02AtanShifted.hi = N3.frac (153070839474878928671349358453720697281024420507569976350082789255759326959720204715693982691256689847357604206328126469688070386539164904410704586833758066197) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ffc4fd8b45b1f8c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (153070839474878928671349358453720697281024420507569976350082789255759326959720204715693982691256689847357604206328126469688070386539164904410704586833758066197 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (36672495997512215122628086543326183700863522297073291059751218170884421062693883333307416203046707101574774962667295222207338522735654084771301401807170728203690265089923071 : Int) * 100000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082P02AtanShifted.hi) = N3.frac (36672495997512215122628086543326183700863522297073291059751218170884421062693883333307416203046707101574774962667295222207338522735654084771301401807170728203690265089923071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (153070839473531403266876066097469785267268923353280458927629937310217510336064175292017413861165338140953025802481469983168479930256777257507382092782474029547 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (36672495997537917130133134534203843000035457887310057081366717351142785703505769176644335112960944994804689476407516369662272417007441498802598177768112258551888249827895297 : Int) * 200000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082P02AtanShifted.lo) = N3.frac (36672495997537917130133134534203843000035457887310057081366717351142785703505769176644335112960944994804689476407516369662272417007441498802598177768112258551888249827895297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G005082P02AtanPositive.lo = N3.frac (36672495997512215122628086543326183700863522297073291059751218170884421062693883333307416203046707101574774962667295222207338522735654084771301401807170728203690265089923071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dcaedffa9a588766
  have hBridge46 : q11EdgeS003G005082P02AtanPositive.hi = N3.frac (36672495997537917130133134534203843000035457887310057081366717351142785703505769176644335112960944994804689476407516369662272417007441498802598177768112258551888249827895297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dcdee59cfd0e97b
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (36672495997512215122628086543326183700863522297073291059751218170884421062693883333307416203046707101574774962667295222207338522735654084771301401807170728203690265089923071 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (36672495997512215122628086543326183700863522297073291059751218170884421062693883333307416203046707101574774962667295222207338522735654084771301401807170728203690265089923071 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082P02AtanShifted.hi) = q11EdgeS003G005082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (36672495997537917130133134534203843000035457887310057081366717351142785703505769176644335112960944994804689476407516369662272417007441498802598177768112258551888249827895297 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (36672495997537917130133134534203843000035457887310057081366717351142785703505769176644335112960944994804689476407516369662272417007441498802598177768112258551888249827895297 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082P02AtanShifted.lo) = q11EdgeS003G005082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G005082P02AtanValue_exact : atanI q11EdgeS003G005082P02AtanArgument = q11EdgeS003G005082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G005082P02AtanArgument q11EdgeS003G005082P02AtanMagnitude q11EdgeS003G005082P02AtanPositive q11EdgeS003G005082P02AtanValue
    q11EdgeS003G005082P02AtanMagnitude_exact q11EdgeS003G005082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P02AtanArgument = N3.frac (95016909228667562989) (11055626505000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt7 : (0 : Int) * 11055626505000000000 ≤ (95016909228667562989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95016909228667562989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G005082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082P02AtanPositive.lo = N3.frac (36672495997512215122628086543326183700863522297073291059751218170884421062693883333307416203046707101574774962667295222207338522735654084771301401807170728203690265089923071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dcaedffa9a588766
  have hBridge10 : q11EdgeS003G005082P02AtanPositive.hi = N3.frac (36672495997537917130133134534203843000035457887310057081366717351142785703505769176644335112960944994804689476407516369662272417007441498802598177768112258551888249827895297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dcdee59cfd0e97b
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1599748601730 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (36672495997512215122628086543326183700863522297073291059751218170884421062693883333307416203046707101574774962667295222207338522735654084771301401807170728203690265089923071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19149563086422103298376813395850875087367236064860218781279579968146834244768600748744778586216109750106254625812318927535484460375088523548241691581059859146262809826820096 rfl
  have hInt13 : (36672495997512215122628086543326183700863522297073291059751218170884421062693883333307416203046707101574774962667295222207338522735654084771301401807170728203690265089923071 : Int) * 1099511627776 < ((1599748601730 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6055544594378189100724747269721638384700907689671380097741763566193395987547393323856401124693352259955572841969893619235488415028229002962387970857135340853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS003G005082P02AtanPositive.lo) = N3.frac (1599748601730) 1099511627776 := root129_rdn_cert (1599748601730 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1599748601732 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (36672495997537917130133134534203843000035457887310057081366717351142785703505769176644335112960944994804689476407516369662272417007441498802598177768112258551888249827895297 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22204111514608095886168827635556631333153033978833724778926386892644769828118840912462809419030844959882498998422992074012173339552551341993220659850534926716909856564969471 rfl
  have hInt17 : (36672495997537917130133134534203843000035457887310057081366717351142785703505769176644335112960944994804689476407516369662272417007441498802598177768112258551888249827895297 : Int) * 1099511627776 ≤ (1599748601732 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3000996166192196512932733030015882138915109775697874100094956641695460404197153160138370291878617050179328469359220472758799535850766184517409002587660273283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS003G005082P02AtanPositive.hi) = N3.frac (1599748601732) 1099511627776 := root129_rup_cert (1599748601732 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G005082P02AtanValue.lo = N3.frac (799874300865) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G005082P02AtanValue.hi = N3.frac (399937150433) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1599748601730 : Int) * 549755813888 = (799874300865 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G005082P02AtanPositive.lo) = q11EdgeS003G005082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1599748601732 : Int) * 274877906944 = (399937150433 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G005082P02AtanPositive.hi) = q11EdgeS003G005082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G005082P02 : EV := ⟨⟨((-197939924129 : Rat) / 549755813888), ((-395879848255 : Rat) / 1099511627776)⟩, ⟨((175777769985 : Rat) / 274877906944), ((703111079941 : Rat) / 1099511627776)⟩, ⟨((799874300865 : Rat) / 549755813888), ((399937150433 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G005082P02AtU_exact : edge q11EdgeS003G005082P02U q11EdgeS003G005082Y = q11EdgeS003G005082P02 := by
  refine q11Edge082_exact q11EdgeS003G005082P02U q11EdgeS003G005082Y q11EdgeS003G005082P02LogArgument q11EdgeS003G005082P02AtanArgument q11EdgeS003G005082P02LogValue q11EdgeS003G005082P02AtanValue q11EdgeS003G005082P02
    q11EdgeS003G005082P02LogArgument_exact q11EdgeS003G005082P02AtanArgument_exact q11EdgeS003G005082P02LogValue_exact q11EdgeS003G005082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P02U = N3.frac (95016909228667562989) (50466150063568805000) := rfl
  have hBridge5 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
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
  have hInt17 : 0 < (50466150063568805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50466150063568804999 rfl
  have hInt18 : (0 : Int) * 50466150063568805000 ≤ (95016909228667562989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95016909228667562989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G005082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10093230012713761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10093230012713760 rfl
  have hInt22 : (0 : Int) * 10093230012713761 ≤ (2211125301000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2211125301000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G005082P02LogValue.lo = N3.frac (175777769985) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G005082P02LogValue.hi = N3.frac (703111079941) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (175777769985 : Int) * (274877906944 : Int) = (175777769985 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P02LogValue.lo) = N3.frac (175777769985) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (703111079941 : Int) * (1099511627776 : Int) = (703111079941 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P02LogValue.hi) = N3.frac (703111079941) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G005082P02AtanValue.lo = N3.frac (799874300865) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G005082P02AtanValue.hi = N3.frac (399937150433) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((175777769985 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-99100136959 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P02LogValue.lo) - (1 : Rat)) = N3.frac (-99100136959) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13872029700995605665331281920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (95016909228667562989 : Int) * (-99100136959 : Int) * (13872029700995605665331281920000 : Int) = (-9416188717981826541290659410451 : Int) * 50466150063568805000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P02LogValue.lo) - (1 : Rat))) = N3.frac (-9416188717981826541290659410451) (13872029700995605665331281920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86700185631222535408320512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2211125301000000 : Int) * (799874300865 : Int) * (86700185631222535408320512 : Int) = (27634723504098245083828125 : Int) * 10093230012713761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G005082Y * q11EdgeS003G005082P02AtanValue.lo) = N3.frac (27634723504098245083828125) (86700185631222535408320512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13872029700995605665331281920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86700185631222535408320512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13872029700995605665331281920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9416188717981826541290659410451 : Int) * 86700185631222535408320512 + (27634723504098245083828125 : Int) * 13872029700995605665331281920000) * (13872029700995605665331281920000 : Int) = (-4994632957326107327878159410451 : Int) * 13872029700995605665331281920000 * 86700185631222535408320512 := rfl
  have hBridge57 : ((q11EdgeS003G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P02AtanValue.lo)) = N3.frac (-4994632957326107327878159410451) (13872029700995605665331281920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((703111079941 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-396400547835 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P02LogValue.hi) - (1 : Rat)) = N3.frac (-396400547835) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11097623760796484532265025536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (95016909228667562989 : Int) * (-396400547835 : Int) * (11097623760796484532265025536000 : Int) = (-7532950974366457851186794015763 : Int) * 50466150063568805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7532950974366457851186794015763) (11097623760796484532265025536000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43350092815611267704160256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2211125301000000 : Int) * (399937150433 : Int) * (43350092815611267704160256 : Int) = (13817361752066396958328125 : Int) * 10093230012713761 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G005082Y * q11EdgeS003G005082P02AtanValue.hi) = N3.frac (13817361752066396958328125) (43350092815611267704160256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11097623760796484532265025536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43350092815611267704160256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11097623760796484532265025536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7532950974366457851186794015763 : Int) * 43350092815611267704160256 + (13817361752066396958328125 : Int) * 11097623760796484532265025536000) * (11097623760796484532265025536000 : Int) = (-3995706365837460229854794015763 : Int) * 11097623760796484532265025536000 * 43350092815611267704160256 := rfl
  have hBridge77 : ((q11EdgeS003G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P02AtanValue.hi)) = N3.frac (-3995706365837460229854794015763) (11097623760796484532265025536000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13872029700995605665331281920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-395879848258 : Int) * 13872029700995605665331281920000 ≤ (-4994632957326107327878159410451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7324469779156220206427379073024 rfl
  have hInt80 : (-4994632957326107327878159410451 : Int) * 1099511627776 < ((-395879848258 : Int)+1) * 13872029700995605665331281920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6547559921839385458903902846975 rfl
  have hBridge81 : (rdn ((q11EdgeS003G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P02AtanValue.lo))) = N3.frac (-395879848258) 1099511627776 := root129_rdn_cert (-395879848258 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11097623760796484532265025536000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-395879848255 : Int)-1) * 11097623760796484532265025536000 < (-3995706365837460229854794015763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9421083566021764778885132582911 rfl
  have hInt84 : (-3995706365837460229854794015763 : Int) * 1099511627776 ≤ (-395879848255 : Int) * 11097623760796484532265025536000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1676540194774719753379892953088 rfl
  have hBridge85 : (rup ((q11EdgeS003G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P02AtanValue.hi))) = N3.frac (-395879848255) 1099511627776 := root129_rup_cert (-395879848255 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G005082P02.g.lo = N3.frac (-197939924129) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-395879848258 : Int) * 549755813888 = (-197939924129 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P02AtanValue.lo))) = q11EdgeS003G005082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G005082P02.g.hi = N3.frac (-395879848255) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-395879848255 : Int) * 1099511627776 = (-395879848255 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P02AtanValue.hi))) = q11EdgeS003G005082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G005082P02.l.lo = N3.frac (175777769985) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (175777769985 : Int) * 274877906944 = (175777769985 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P02LogValue.lo) = q11EdgeS003G005082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G005082P02.l.hi = N3.frac (703111079941) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (703111079941 : Int) * 1099511627776 = (703111079941 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P02LogValue.hi) = q11EdgeS003G005082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G005082P02.a.lo = N3.frac (799874300865) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (799874300865 : Int) * 549755813888 = (799874300865 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G005082P02AtanValue.lo = q11EdgeS003G005082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G005082P02.a.hi = N3.frac (399937150433) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (399937150433 : Int) * 274877906944 = (399937150433 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G005082P02AtanValue.hi = q11EdgeS003G005082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G005082P02_exact : edge (q11EdgeS003G005082X - pinnedEdge 2) q11EdgeS003G005082Y = q11EdgeS003G005082P02 := by
  rw [q11EdgeS003G005082P02U_exact]
  exact q11EdgeS003G005082P02AtU_exact

end Li2Lean.P0.Q11Data
end
