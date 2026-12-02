/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G007.Coordinates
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
def q11EdgeS004G007082F04U : Rat := ((1459576146841844636341 : Rat) / 217999941800047045000)
def q11EdgeS004G007082F04LogArgument : Rat := ((2149241227388411358128339035308110537868281 : Rat) / 47523974624823898854523964213232025000000)
def q11EdgeS004G007082F04AtanArgument : Rat := ((1459576146841844636341 : Rat) / 137399777870000000000)
theorem q11EdgeS004G007082F04U_exact : q11EdgeS004G007082X + frequencyEdge 4 = q11EdgeS004G007082F04U := by
  have hBridge1 : q11EdgeS004G007082X = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478576408741632933841 : Int) * 2 + (9 : Int) * 217999941800047045000) * (217999941800047045000 : Int) = (1459576146841844636341 : Int) * 217999941800047045000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G007082X + frequencyEdge 4) = N3.frac (1459576146841844636341) (217999941800047045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G007082F04U = N3.frac (1459576146841844636341) (217999941800047045000) := rfl
  have hInt9 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1459576146841844636341 : Int) * 217999941800047045000 = (1459576146841844636341 : Int) * 217999941800047045000 := rfl
  have hBridge12 : (q11EdgeS004G007082X + frequencyEdge 4) = q11EdgeS004G007082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G007082F04LogArgument_exact : q11EdgeS004G007082F04U ^ 2 + q11EdgeS004G007082Y ^ 2 = q11EdgeS004G007082F04LogArgument := by
  have hBridge1 : q11EdgeS004G007082F04U = N3.frac (1459576146841844636341) (217999941800047045000) := rfl
  have hInt2 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1459576146841844636341 : Int) * (1459576146841844636341 : Int) * (47523974624823898854523964213232025000000 : Int) = (2130362528429686016391439035308110537868281 : Int) * 217999941800047045000 * 217999941800047045000 := rfl
  have hBridge6 : (q11EdgeS004G007082F04U * q11EdgeS004G007082F04U) = N3.frac (2130362528429686016391439035308110537868281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F04U ^ 2) = (q11EdgeS004G007082F04U * q11EdgeS004G007082F04U) := pow_two q11EdgeS004G007082F04U
  have hBridge8 : (q11EdgeS004G007082F04U ^ 2) = N3.frac (2130362528429686016391439035308110537868281) (47523974624823898854523964213232025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt10 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1900958984992955954180958568529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27479955574000000 : Int) * (27479955574000000 : Int) * (1900958984992955954180958568529281 : Int) = (755147958349013669476000000000000 : Int) * 43599988360009409 * 43599988360009409 := rfl
  have hBridge14 : (q11EdgeS004G007082Y * q11EdgeS004G007082Y) = N3.frac (755147958349013669476000000000000) (1900958984992955954180958568529281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G007082Y ^ 2) = (q11EdgeS004G007082Y * q11EdgeS004G007082Y) := pow_two q11EdgeS004G007082Y
  have hBridge16 : (q11EdgeS004G007082Y ^ 2) = N3.frac (755147958349013669476000000000000) (1900958984992955954180958568529281) := hBridge15.trans hBridge14
  have hInt17 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1900958984992955954180958568529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2130362528429686016391439035308110537868281 : Int) * 1900958984992955954180958568529281 + (755147958349013669476000000000000 : Int) * 47523974624823898854523964213232025000000) * (47523974624823898854523964213232025000000 : Int) = (2149241227388411358128339035308110537868281 : Int) * 47523974624823898854523964213232025000000 * 1900958984992955954180958568529281 := rfl
  have hBridge21 : ((q11EdgeS004G007082F04U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = N3.frac (2149241227388411358128339035308110537868281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G007082F04LogArgument = N3.frac (2149241227388411358128339035308110537868281) (47523974624823898854523964213232025000000) := rfl
  have hInt23 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2149241227388411358128339035308110537868281 : Int) * 47523974624823898854523964213232025000000 = (2149241227388411358128339035308110537868281 : Int) * 47523974624823898854523964213232025000000 := rfl
  have hBridge26 : ((q11EdgeS004G007082F04U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = q11EdgeS004G007082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G007082F04AtanArgument_exact : q11EdgeS004G007082F04U / q11EdgeS004G007082Y = q11EdgeS004G007082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G007082F04U = N3.frac (1459576146841844636341) (217999941800047045000) := rfl
  have hBridge2 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27479955574000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1459576146841844636341 : Int) * 43599988360009409 * (137399777870000000000 : Int) = (1459576146841844636341 : Int) * 217999941800047045000 * (27479955574000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G007082F04U / q11EdgeS004G007082Y) = N3.frac (1459576146841844636341) (137399777870000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G007082F04AtanArgument = N3.frac (1459576146841844636341) (137399777870000000000) := rfl
  have hInt10 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1459576146841844636341 : Int) * 137399777870000000000 = (1459576146841844636341 : Int) * 137399777870000000000 := rfl
  have hBridge13 : (q11EdgeS004G007082F04U / q11EdgeS004G007082Y) = q11EdgeS004G007082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G007082F04LogK : Int := 6
def q11EdgeS004G007082F04LogDown : Rat := ((388474274541 : Rat) / 549755813888)
def q11EdgeS004G007082F04LogUp : Rat := ((776948549083 : Rat) / 1099511627776)
def q11EdgeS004G007082F04LogY : Rat := ((-161281539347 : Rat) / 938230088429)
theorem q11EdgeS004G007082F04LogK_exact : logRed q11EdgeS004G007082F04LogArgument = q11EdgeS004G007082F04LogK := by
  have hBridge1 : q11EdgeS004G007082F04LogArgument = N3.frac (2149241227388411358128339035308110537868281) (47523974624823898854523964213232025000000) := rfl
  have hInt2 : (47523974624823898854523964213232025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (18840992180734592551777827409769844498121 : Int) * 2149241227388411358128339035308110537868281 + (-852071769657618944017291939924115648015986 : Int) * 47523974624823898854523964213232025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G007082F04LogArgument.num = (2149241227388411358128339035308110537868281 : Int) ∧ q11EdgeS004G007082F04LogArgument.den = (47523974624823898854523964213232025000000 : Nat) := N3.canonical hInt2 (18840992180734592551777827409769844498121) (-852071769657618944017291939924115648015986) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2149241227388411358128339035308110537868281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2149241227388411358128339035308110537868281 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2149241227388411358128339035308110537868281 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 47523974624823898854523964213232025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (47523974624823898854523964213232025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 47523974624823898854523964213232025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1520767187994364763344766854823424800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2149241227388411358128339035308110537868281 : Int) * 1 * (1520767187994364763344766854823424800000000 : Int) = (2149241227388411358128339035308110537868281 : Int) * 47523974624823898854523964213232025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G007082F04LogArgument / pow2z (5 : Int)) = N3.frac (2149241227388411358128339035308110537868281) (1520767187994364763344766854823424800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1520767187994364763344766854823424800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1520767187994364763344766854823424799999999 rfl
  have hInt41 : (4 : Int) * 1520767187994364763344766854823424800000000 < (2149241227388411358128339035308110537868281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364654930187775021005949686630632413604842 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G007082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 135 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G007082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G007082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2149241227388411358128339035308110537868281 : Int) - (Nat.log2 47523974624823898854523964213232025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G007082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G007082F04LogDown_exact : rdn (q11EdgeS004G007082F04LogArgument / pow2z q11EdgeS004G007082F04LogK) = q11EdgeS004G007082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G007082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G007082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F04LogArgument = N3.frac (2149241227388411358128339035308110537868281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3041534375988729526689533709646849600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2149241227388411358128339035308110537868281 : Int) * 1 * (3041534375988729526689533709646849600000000 : Int) = (2149241227388411358128339035308110537868281 : Int) * 47523974624823898854523964213232025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F04LogArgument / pow2z q11EdgeS004G007082F04LogK) = N3.frac (2149241227388411358128339035308110537868281) (3041534375988729526689533709646849600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3041534375988729526689533709646849600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (776948549082 : Int) * 3041534375988729526689533709646849600000000 ≤ (2149241227388411358128339035308110537868281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1650660828411131041573291854220464188973056 rfl
  have hInt18 : (2149241227388411358128339035308110537868281 : Int) * 1099511627776 < ((776948549082 : Int)+1) * 3041534375988729526689533709646849600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390873547577598485116241855426385411026943 rfl
  have hBridge19 : (rdn (q11EdgeS004G007082F04LogArgument / pow2z q11EdgeS004G007082F04LogK)) = N3.frac (776948549082) 1099511627776 := root129_rdn_cert (776948549082 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082F04LogDown = N3.frac (388474274541) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (776948549082 : Int) * 549755813888 = (388474274541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G007082F04LogArgument / pow2z q11EdgeS004G007082F04LogK)) = q11EdgeS004G007082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082F04LogUp_exact : rup (q11EdgeS004G007082F04LogArgument / pow2z q11EdgeS004G007082F04LogK) = q11EdgeS004G007082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G007082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G007082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F04LogArgument = N3.frac (2149241227388411358128339035308110537868281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3041534375988729526689533709646849600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2149241227388411358128339035308110537868281 : Int) * 1 * (3041534375988729526689533709646849600000000 : Int) = (2149241227388411358128339035308110537868281 : Int) * 47523974624823898854523964213232025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F04LogArgument / pow2z q11EdgeS004G007082F04LogK) = N3.frac (2149241227388411358128339035308110537868281) (3041534375988729526689533709646849600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3041534375988729526689533709646849600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((776948549083 : Int)-1) * 3041534375988729526689533709646849600000000 < (2149241227388411358128339035308110537868281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1650660828411131041573291854220464188973055 rfl
  have hInt18 : (2149241227388411358128339035308110537868281 : Int) * 1099511627776 ≤ (776948549083 : Int) * 3041534375988729526689533709646849600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1390873547577598485116241855426385411026944 rfl
  have hBridge19 : (rup (q11EdgeS004G007082F04LogArgument / pow2z q11EdgeS004G007082F04LogK)) = N3.frac (776948549083) 1099511627776 := root129_rup_cert (776948549083 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082F04LogUp = N3.frac (776948549083) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (776948549083 : Int) * 1099511627776 = (776948549083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G007082F04LogArgument / pow2z q11EdgeS004G007082F04LogK)) = q11EdgeS004G007082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082F04LogY_exact : logCoordinate q11EdgeS004G007082F04LogDown = q11EdgeS004G007082F04LogY := by
  have hBridge1 : q11EdgeS004G007082F04LogDown = N3.frac (388474274541) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((388474274541 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-161281539347 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G007082F04LogDown - (1 : Rat)) = N3.frac (-161281539347) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((388474274541 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (938230088429 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G007082F04LogDown + (1 : Rat)) = N3.frac (938230088429) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-161281539347 : Int) * 549755813888 * (938230088429 : Int) = (-161281539347 : Int) * 549755813888 * (938230088429 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G007082F04LogDown - (1 : Rat)) / (q11EdgeS004G007082F04LogDown + (1 : Rat))) = N3.frac (-161281539347) (938230088429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G007082F04LogDown = ((q11EdgeS004G007082F04LogDown - (1 : Rat)) / (q11EdgeS004G007082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G007082F04LogDown = N3.frac (-161281539347) (938230088429) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G007082F04LogY = N3.frac (-161281539347) (938230088429) := rfl
  have hInt23 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-161281539347 : Int) * 938230088429 = (-161281539347 : Int) * 938230088429 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G007082F04LogDown = q11EdgeS004G007082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G007082F04LogH0 : Rat := ((1849823636393469461599967265919434929708851369384480542615561163273257861977790069201200901759020686826713356865974540865228 : Rat) / 1831457321361826896465114007104819075526318796997203759395943141587252081537504505823916430622471350531802016931051532336465)
def q11EdgeS004G007082F04LogH1 : Rat := ((706078048163505497210437437978629055039483636496104529693243229279862293563345201563539563412087107 : Rat) / 2080549677548534679683910999622495952484783375206270849538441036706824459096185055098961781492541865)
def q11EdgeS004G007082F04LogH2 : Rat := ((482916230403949471447754639421572801482632052870970071055425590748113759328 : Rat) / 2363520520111604793468520713377618720100935285178843755589324216148632371265)
def q11EdgeS004G007082F04LogH3 : Rat := ((78519379099362385003502605795210992576711844890335 : Rat) / 536995517028053881875705718656289908285327823452933)
def q11EdgeS004G007082F04LogH4 : Rat := ((9917138301575621939246132 : Rat) / 87147294184515426809116059)
def q11EdgeS004G007082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082F04LogP1 : Rat := ((26011734934137909186409 : Rat) / 880275698833489159688041)
def q11EdgeS004G007082F04LogP2 : Rat := ((676610354283850498759688025567707992310315281 : Rat) / 774885305956787708334351686372712710368438417681)
def q11EdgeS004G007082F04LogP3 : Rat := ((17599809189324661354095891755732772605101933562904128862660990215929 : Rat) / 682112704216913360308375386256167018788148711451325759188838157618652921)
def q11EdgeS004G007082F04LogP4 : Rat := ((457801571524117688978309257463979564632610589120727826329889446433429044223147077622108961 : Rat) / 600447237387744496301273015764068095955204437288967056143850227043816582711741718643279013417761)
def q11EdgeS004G007082F04LogP5 : Rat := ((11908213130917126756190086373239961424161438069031841700986428083357430077026015316671866006518554591162258311049 : Rat) / 528559111504134746454578357028807814004709609523002527964197154859235809967533767914550196427841659605137667223968696201)
def q11EdgeS004G007082F04LogP6 : Rat := ((309753283500636793487365522014233367457957430865245709211078274903045044892766725854560413591375147712700239926074950151149866045333041 : Rat) / 465277741254110333514395823012748126165747237826040288995608342136896745422597538148577681965626951836012545151529836028591282231344630661832241)
theorem q11EdgeS004G007082F04LogH6_exact : hsum (q11EdgeS004G007082F04LogY ^ 2) 6 0 = q11EdgeS004G007082F04LogH6 := by
  have hBridge1 : q11EdgeS004G007082F04LogY = N3.frac (-161281539347) (938230088429) := rfl
  have hInt2 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161281539347 : Int) * (-161281539347 : Int) * (880275698833489159688041 : Int) = (26011734934137909186409 : Int) * 938230088429 * 938230088429 := rfl
  have hBridge6 : (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) = N3.frac (26011734934137909186409) (880275698833489159688041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F04LogY ^ 2) = (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) := pow_two q11EdgeS004G007082F04LogY
  have hBridge8 : (q11EdgeS004G007082F04LogY ^ 2) = N3.frac (26011734934137909186409) (880275698833489159688041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G007082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G007082F04LogH5_exact : hsum (q11EdgeS004G007082F04LogY ^ 2) 5 1 = q11EdgeS004G007082F04LogH5 := by
  have hBridge1 : q11EdgeS004G007082F04LogY = N3.frac (-161281539347) (938230088429) := rfl
  have hInt2 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161281539347 : Int) * (-161281539347 : Int) * (880275698833489159688041 : Int) = (26011734934137909186409 : Int) * 938230088429 * 938230088429 := rfl
  have hBridge6 : (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) = N3.frac (26011734934137909186409) (880275698833489159688041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F04LogY ^ 2) = (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) := pow_two q11EdgeS004G007082F04LogY
  have hBridge8 : (q11EdgeS004G007082F04LogY ^ 2) = N3.frac (26011734934137909186409) (880275698833489159688041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26011734934137909186409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 880275698833489159688041 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G007082F04LogY ^ 2) * q11EdgeS004G007082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082F04LogY ^ 2) * q11EdgeS004G007082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082F04LogY ^ 2) * q11EdgeS004G007082F04LogH6)) = q11EdgeS004G007082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F04LogY ^ 2) 5 0 q11EdgeS004G007082F04LogH6 q11EdgeS004G007082F04LogH5 q11EdgeS004G007082F04LogH6_exact hBridge32
theorem q11EdgeS004G007082F04LogH4_exact : hsum (q11EdgeS004G007082F04LogY ^ 2) 4 2 = q11EdgeS004G007082F04LogH4 := by
  have hBridge1 : q11EdgeS004G007082F04LogY = N3.frac (-161281539347) (938230088429) := rfl
  have hInt2 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161281539347 : Int) * (-161281539347 : Int) * (880275698833489159688041 : Int) = (26011734934137909186409 : Int) * 938230088429 * 938230088429 := rfl
  have hBridge6 : (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) = N3.frac (26011734934137909186409) (880275698833489159688041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F04LogY ^ 2) = (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) := pow_two q11EdgeS004G007082F04LogY
  have hBridge8 : (q11EdgeS004G007082F04LogY ^ 2) = N3.frac (26011734934137909186409) (880275698833489159688041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F04LogH4 = N3.frac (9917138301575621939246132) (87147294184515426809116059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9683032687168380756568451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26011734934137909186409 : Int) * (1 : Int) * (9683032687168380756568451 : Int) = (26011734934137909186409 : Int) * 880275698833489159688041 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G007082F04LogY ^ 2) * q11EdgeS004G007082F04LogH5) = N3.frac (26011734934137909186409) (9683032687168380756568451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9683032687168380756568451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87147294184515426809116059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9683032687168380756568451 + (26011734934137909186409 : Int) * 9) * (87147294184515426809116059 : Int) = (9917138301575621939246132 : Int) * 9 * 9683032687168380756568451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082F04LogY ^ 2) * q11EdgeS004G007082F04LogH5)) = N3.frac (9917138301575621939246132) (87147294184515426809116059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87147294184515426809116059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87147294184515426809116059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9917138301575621939246132 : Int) * 87147294184515426809116059 = (9917138301575621939246132 : Int) * 87147294184515426809116059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082F04LogY ^ 2) * q11EdgeS004G007082F04LogH5)) = q11EdgeS004G007082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F04LogY ^ 2) 4 1 q11EdgeS004G007082F04LogH5 q11EdgeS004G007082F04LogH4 q11EdgeS004G007082F04LogH5_exact hBridge32
theorem q11EdgeS004G007082F04LogH3_exact : hsum (q11EdgeS004G007082F04LogY ^ 2) 3 3 = q11EdgeS004G007082F04LogH3 := by
  have hBridge1 : q11EdgeS004G007082F04LogY = N3.frac (-161281539347) (938230088429) := rfl
  have hInt2 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161281539347 : Int) * (-161281539347 : Int) * (880275698833489159688041 : Int) = (26011734934137909186409 : Int) * 938230088429 * 938230088429 := rfl
  have hBridge6 : (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) = N3.frac (26011734934137909186409) (880275698833489159688041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F04LogY ^ 2) = (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) := pow_two q11EdgeS004G007082F04LogY
  have hBridge8 : (q11EdgeS004G007082F04LogY ^ 2) = N3.frac (26011734934137909186409) (880275698833489159688041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F04LogH3 = N3.frac (78519379099362385003502605795210992576711844890335) (536995517028053881875705718656289908285327823452933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F04LogH4 = N3.frac (9917138301575621939246132) (87147294184515426809116059) := rfl
  have hInt19 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87147294184515426809116059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76713645289721983125100816950898558326475403350419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26011734934137909186409 : Int) * (9917138301575621939246132 : Int) * (76713645289721983125100816950898558326475403350419 : Int) = (257961972805771696914541263473204892890920219988 : Int) * 880275698833489159688041 * 87147294184515426809116059 := rfl
  have hBridge23 : ((q11EdgeS004G007082F04LogY ^ 2) * q11EdgeS004G007082F04LogH4) = N3.frac (257961972805771696914541263473204892890920219988) (76713645289721983125100816950898558326475403350419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76713645289721983125100816950898558326475403350419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (536995517028053881875705718656289908285327823452933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76713645289721983125100816950898558326475403350419 + (257961972805771696914541263473204892890920219988 : Int) * 7) * (536995517028053881875705718656289908285327823452933 : Int) = (78519379099362385003502605795210992576711844890335 : Int) * 7 * 76713645289721983125100816950898558326475403350419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082F04LogY ^ 2) * q11EdgeS004G007082F04LogH4)) = N3.frac (78519379099362385003502605795210992576711844890335) (536995517028053881875705718656289908285327823452933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (536995517028053881875705718656289908285327823452933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (536995517028053881875705718656289908285327823452933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78519379099362385003502605795210992576711844890335 : Int) * 536995517028053881875705718656289908285327823452933 = (78519379099362385003502605795210992576711844890335 : Int) * 536995517028053881875705718656289908285327823452933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082F04LogY ^ 2) * q11EdgeS004G007082F04LogH4)) = q11EdgeS004G007082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F04LogY ^ 2) 3 2 q11EdgeS004G007082F04LogH4 q11EdgeS004G007082F04LogH3 q11EdgeS004G007082F04LogH4_exact hBridge32
theorem q11EdgeS004G007082F04LogH2_exact : hsum (q11EdgeS004G007082F04LogY ^ 2) 2 4 = q11EdgeS004G007082F04LogH2 := by
  have hBridge1 : q11EdgeS004G007082F04LogY = N3.frac (-161281539347) (938230088429) := rfl
  have hInt2 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161281539347 : Int) * (-161281539347 : Int) * (880275698833489159688041 : Int) = (26011734934137909186409 : Int) * 938230088429 * 938230088429 := rfl
  have hBridge6 : (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) = N3.frac (26011734934137909186409) (880275698833489159688041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F04LogY ^ 2) = (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) := pow_two q11EdgeS004G007082F04LogY
  have hBridge8 : (q11EdgeS004G007082F04LogY ^ 2) = N3.frac (26011734934137909186409) (880275698833489159688041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F04LogH2 = N3.frac (482916230403949471447754639421572801482632052870970071055425590748113759328) (2363520520111604793468520713377618720100935285178843755589324216148632371265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F04LogH3 = N3.frac (78519379099362385003502605795210992576711844890335) (536995517028053881875705718656289908285327823452933) := rfl
  have hInt19 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (536995517028053881875705718656289908285327823452933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (472704104022320958693704142675523744020187057035768751117864843229726474253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26011734934137909186409 : Int) * (78519379099362385003502605795210992576711844890335 : Int) * (472704104022320958693704142675523744020187057035768751117864843229726474253 : Int) = (2042425276325702550810099349209811492488999167040263987512149503677457015 : Int) * 880275698833489159688041 * 536995517028053881875705718656289908285327823452933 := rfl
  have hBridge23 : ((q11EdgeS004G007082F04LogY ^ 2) * q11EdgeS004G007082F04LogH3) = N3.frac (2042425276325702550810099349209811492488999167040263987512149503677457015) (472704104022320958693704142675523744020187057035768751117864843229726474253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (472704104022320958693704142675523744020187057035768751117864843229726474253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2363520520111604793468520713377618720100935285178843755589324216148632371265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 472704104022320958693704142675523744020187057035768751117864843229726474253 + (2042425276325702550810099349209811492488999167040263987512149503677457015 : Int) * 5) * (2363520520111604793468520713377618720100935285178843755589324216148632371265 : Int) = (482916230403949471447754639421572801482632052870970071055425590748113759328 : Int) * 5 * 472704104022320958693704142675523744020187057035768751117864843229726474253 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082F04LogY ^ 2) * q11EdgeS004G007082F04LogH3)) = N3.frac (482916230403949471447754639421572801482632052870970071055425590748113759328) (2363520520111604793468520713377618720100935285178843755589324216148632371265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2363520520111604793468520713377618720100935285178843755589324216148632371265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2363520520111604793468520713377618720100935285178843755589324216148632371265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (482916230403949471447754639421572801482632052870970071055425590748113759328 : Int) * 2363520520111604793468520713377618720100935285178843755589324216148632371265 = (482916230403949471447754639421572801482632052870970071055425590748113759328 : Int) * 2363520520111604793468520713377618720100935285178843755589324216148632371265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082F04LogY ^ 2) * q11EdgeS004G007082F04LogH3)) = q11EdgeS004G007082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F04LogY ^ 2) 2 3 q11EdgeS004G007082F04LogH3 q11EdgeS004G007082F04LogH2 q11EdgeS004G007082F04LogH3_exact hBridge32
theorem q11EdgeS004G007082F04LogH1_exact : hsum (q11EdgeS004G007082F04LogY ^ 2) 1 5 = q11EdgeS004G007082F04LogH1 := by
  have hBridge1 : q11EdgeS004G007082F04LogY = N3.frac (-161281539347) (938230088429) := rfl
  have hInt2 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161281539347 : Int) * (-161281539347 : Int) * (880275698833489159688041 : Int) = (26011734934137909186409 : Int) * 938230088429 * 938230088429 := rfl
  have hBridge6 : (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) = N3.frac (26011734934137909186409) (880275698833489159688041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F04LogY ^ 2) = (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) := pow_two q11EdgeS004G007082F04LogY
  have hBridge8 : (q11EdgeS004G007082F04LogY ^ 2) = N3.frac (26011734934137909186409) (880275698833489159688041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F04LogH1 = N3.frac (706078048163505497210437437978629055039483636496104529693243229279862293563345201563539563412087107) (2080549677548534679683910999622495952484783375206270849538441036706824459096185055098961781492541865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F04LogH2 = N3.frac (482916230403949471447754639421572801482632052870970071055425590748113759328) (2363520520111604793468520713377618720100935285178843755589324216148632371265) := rfl
  have hInt19 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2363520520111604793468520713377618720100935285178843755589324216148632371265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2080549677548534679683910999622495952484783375206270849538441036706824459096185055098961781492541865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26011734934137909186409 : Int) * (482916230403949471447754639421572801482632052870970071055425590748113759328 : Int) * (2080549677548534679683910999622495952484783375206270849538441036706824459096185055098961781492541865 : Int) = (12561488980660603982467104771130404211222511427347579847096217044254140531283516530552302914573152 : Int) * 880275698833489159688041 * 2363520520111604793468520713377618720100935285178843755589324216148632371265 := rfl
  have hBridge23 : ((q11EdgeS004G007082F04LogY ^ 2) * q11EdgeS004G007082F04LogH2) = N3.frac (12561488980660603982467104771130404211222511427347579847096217044254140531283516530552302914573152) (2080549677548534679683910999622495952484783375206270849538441036706824459096185055098961781492541865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2080549677548534679683910999622495952484783375206270849538441036706824459096185055098961781492541865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2080549677548534679683910999622495952484783375206270849538441036706824459096185055098961781492541865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2080549677548534679683910999622495952484783375206270849538441036706824459096185055098961781492541865 + (12561488980660603982467104771130404211222511427347579847096217044254140531283516530552302914573152 : Int) * 3) * (2080549677548534679683910999622495952484783375206270849538441036706824459096185055098961781492541865 : Int) = (706078048163505497210437437978629055039483636496104529693243229279862293563345201563539563412087107 : Int) * 3 * 2080549677548534679683910999622495952484783375206270849538441036706824459096185055098961781492541865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082F04LogY ^ 2) * q11EdgeS004G007082F04LogH2)) = N3.frac (706078048163505497210437437978629055039483636496104529693243229279862293563345201563539563412087107) (2080549677548534679683910999622495952484783375206270849538441036706824459096185055098961781492541865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2080549677548534679683910999622495952484783375206270849538441036706824459096185055098961781492541865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2080549677548534679683910999622495952484783375206270849538441036706824459096185055098961781492541865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (706078048163505497210437437978629055039483636496104529693243229279862293563345201563539563412087107 : Int) * 2080549677548534679683910999622495952484783375206270849538441036706824459096185055098961781492541865 = (706078048163505497210437437978629055039483636496104529693243229279862293563345201563539563412087107 : Int) * 2080549677548534679683910999622495952484783375206270849538441036706824459096185055098961781492541865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082F04LogY ^ 2) * q11EdgeS004G007082F04LogH2)) = q11EdgeS004G007082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F04LogY ^ 2) 1 4 q11EdgeS004G007082F04LogH2 q11EdgeS004G007082F04LogH1 q11EdgeS004G007082F04LogH2_exact hBridge32
theorem q11EdgeS004G007082F04LogH0_exact : hsum (q11EdgeS004G007082F04LogY ^ 2) 0 6 = q11EdgeS004G007082F04LogH0 := by
  have hBridge1 : q11EdgeS004G007082F04LogY = N3.frac (-161281539347) (938230088429) := rfl
  have hInt2 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161281539347 : Int) * (-161281539347 : Int) * (880275698833489159688041 : Int) = (26011734934137909186409 : Int) * 938230088429 * 938230088429 := rfl
  have hBridge6 : (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) = N3.frac (26011734934137909186409) (880275698833489159688041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F04LogY ^ 2) = (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) := pow_two q11EdgeS004G007082F04LogY
  have hBridge8 : (q11EdgeS004G007082F04LogY ^ 2) = N3.frac (26011734934137909186409) (880275698833489159688041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F04LogH0 = N3.frac (1849823636393469461599967265919434929708851369384480542615561163273257861977790069201200901759020686826713356865974540865228) (1831457321361826896465114007104819075526318796997203759395943141587252081537504505823916430622471350531802016931051532336465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F04LogH1 = N3.frac (706078048163505497210437437978629055039483636496104529693243229279862293563345201563539563412087107) (2080549677548534679683910999622495952484783375206270849538441036706824459096185055098961781492541865) := rfl
  have hInt19 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2080549677548534679683910999622495952484783375206270849538441036706824459096185055098961781492541865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1831457321361826896465114007104819075526318796997203759395943141587252081537504505823916430622471350531802016931051532336465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26011734934137909186409 : Int) * (706078048163505497210437437978629055039483636496104529693243229279862293563345201563539563412087107 : Int) * (1831457321361826896465114007104819075526318796997203759395943141587252081537504505823916430622471350531802016931051532336465 : Int) = (18366315031642565134853258814615854182532572387276783219618021686005780440285563377284471136549336294911339934923008528763 : Int) * 880275698833489159688041 * 2080549677548534679683910999622495952484783375206270849538441036706824459096185055098961781492541865 := rfl
  have hBridge23 : ((q11EdgeS004G007082F04LogY ^ 2) * q11EdgeS004G007082F04LogH1) = N3.frac (18366315031642565134853258814615854182532572387276783219618021686005780440285563377284471136549336294911339934923008528763) (1831457321361826896465114007104819075526318796997203759395943141587252081537504505823916430622471350531802016931051532336465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1831457321361826896465114007104819075526318796997203759395943141587252081537504505823916430622471350531802016931051532336465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1831457321361826896465114007104819075526318796997203759395943141587252081537504505823916430622471350531802016931051532336465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1831457321361826896465114007104819075526318796997203759395943141587252081537504505823916430622471350531802016931051532336465 + (18366315031642565134853258814615854182532572387276783219618021686005780440285563377284471136549336294911339934923008528763 : Int) * 1) * (1831457321361826896465114007104819075526318796997203759395943141587252081537504505823916430622471350531802016931051532336465 : Int) = (1849823636393469461599967265919434929708851369384480542615561163273257861977790069201200901759020686826713356865974540865228 : Int) * 1 * 1831457321361826896465114007104819075526318796997203759395943141587252081537504505823916430622471350531802016931051532336465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082F04LogY ^ 2) * q11EdgeS004G007082F04LogH1)) = N3.frac (1849823636393469461599967265919434929708851369384480542615561163273257861977790069201200901759020686826713356865974540865228) (1831457321361826896465114007104819075526318796997203759395943141587252081537504505823916430622471350531802016931051532336465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1831457321361826896465114007104819075526318796997203759395943141587252081537504505823916430622471350531802016931051532336465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1831457321361826896465114007104819075526318796997203759395943141587252081537504505823916430622471350531802016931051532336465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1849823636393469461599967265919434929708851369384480542615561163273257861977790069201200901759020686826713356865974540865228 : Int) * 1831457321361826896465114007104819075526318796997203759395943141587252081537504505823916430622471350531802016931051532336465 = (1849823636393469461599967265919434929708851369384480542615561163273257861977790069201200901759020686826713356865974540865228 : Int) * 1831457321361826896465114007104819075526318796997203759395943141587252081537504505823916430622471350531802016931051532336465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082F04LogY ^ 2) * q11EdgeS004G007082F04LogH1)) = q11EdgeS004G007082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F04LogY ^ 2) 0 5 q11EdgeS004G007082F04LogH1 q11EdgeS004G007082F04LogH0 q11EdgeS004G007082F04LogH1_exact hBridge32
theorem q11EdgeS004G007082F04LogP0_exact : (q11EdgeS004G007082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G007082F04LogP0 := by
  have hBridge1 : q11EdgeS004G007082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G007082F04LogP1_exact : (q11EdgeS004G007082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G007082F04LogP1 := by
  have hBridge1 : q11EdgeS004G007082F04LogP1 = N3.frac (26011734934137909186409) (880275698833489159688041) := rfl
  have hBridge2 : q11EdgeS004G007082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082F04LogY = N3.frac (-161281539347) (938230088429) := rfl
  have hInt4 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-161281539347 : Int) * (-161281539347 : Int) * (880275698833489159688041 : Int) = (26011734934137909186409 : Int) * 938230088429 * 938230088429 := rfl
  have hBridge8 : (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) = N3.frac (26011734934137909186409) (880275698833489159688041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F04LogY ^ 2) = (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) := pow_two q11EdgeS004G007082F04LogY
  have hBridge10 : (q11EdgeS004G007082F04LogY ^ 2) = N3.frac (26011734934137909186409) (880275698833489159688041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26011734934137909186409 : Int) * (880275698833489159688041 : Int) = (26011734934137909186409 : Int) * 1 * 880275698833489159688041 := rfl
  have hBridge15 : (q11EdgeS004G007082F04LogP0 * (q11EdgeS004G007082F04LogY ^ 2)) = N3.frac (26011734934137909186409) (880275698833489159688041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26011734934137909186409 : Int) * 880275698833489159688041 = (26011734934137909186409 : Int) * 880275698833489159688041 := rfl
  have hBridge19 : (q11EdgeS004G007082F04LogP0 * (q11EdgeS004G007082F04LogY ^ 2)) = q11EdgeS004G007082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F04LogY ^ 2) 0 q11EdgeS004G007082F04LogP0 q11EdgeS004G007082F04LogP1 q11EdgeS004G007082F04LogP0_exact hBridge19
theorem q11EdgeS004G007082F04LogP2_exact : (q11EdgeS004G007082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G007082F04LogP2 := by
  have hBridge1 : q11EdgeS004G007082F04LogP2 = N3.frac (676610354283850498759688025567707992310315281) (774885305956787708334351686372712710368438417681) := rfl
  have hBridge2 : q11EdgeS004G007082F04LogP1 = N3.frac (26011734934137909186409) (880275698833489159688041) := rfl
  have hBridge3 : q11EdgeS004G007082F04LogY = N3.frac (-161281539347) (938230088429) := rfl
  have hInt4 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-161281539347 : Int) * (-161281539347 : Int) * (880275698833489159688041 : Int) = (26011734934137909186409 : Int) * 938230088429 * 938230088429 := rfl
  have hBridge8 : (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) = N3.frac (26011734934137909186409) (880275698833489159688041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F04LogY ^ 2) = (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) := pow_two q11EdgeS004G007082F04LogY
  have hBridge10 : (q11EdgeS004G007082F04LogY ^ 2) = N3.frac (26011734934137909186409) (880275698833489159688041) := hBridge9.trans hBridge8
  have hInt11 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (774885305956787708334351686372712710368438417681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26011734934137909186409 : Int) * (26011734934137909186409 : Int) * (774885305956787708334351686372712710368438417681 : Int) = (676610354283850498759688025567707992310315281 : Int) * 880275698833489159688041 * 880275698833489159688041 := rfl
  have hBridge15 : (q11EdgeS004G007082F04LogP1 * (q11EdgeS004G007082F04LogY ^ 2)) = N3.frac (676610354283850498759688025567707992310315281) (774885305956787708334351686372712710368438417681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (774885305956787708334351686372712710368438417681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (774885305956787708334351686372712710368438417681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (676610354283850498759688025567707992310315281 : Int) * 774885305956787708334351686372712710368438417681 = (676610354283850498759688025567707992310315281 : Int) * 774885305956787708334351686372712710368438417681 := rfl
  have hBridge19 : (q11EdgeS004G007082F04LogP1 * (q11EdgeS004G007082F04LogY ^ 2)) = q11EdgeS004G007082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F04LogY ^ 2) 1 q11EdgeS004G007082F04LogP1 q11EdgeS004G007082F04LogP2 q11EdgeS004G007082F04LogP1_exact hBridge19
theorem q11EdgeS004G007082F04LogP3_exact : (q11EdgeS004G007082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G007082F04LogP3 := by
  have hBridge1 : q11EdgeS004G007082F04LogP3 = N3.frac (17599809189324661354095891755732772605101933562904128862660990215929) (682112704216913360308375386256167018788148711451325759188838157618652921) := rfl
  have hBridge2 : q11EdgeS004G007082F04LogP2 = N3.frac (676610354283850498759688025567707992310315281) (774885305956787708334351686372712710368438417681) := rfl
  have hBridge3 : q11EdgeS004G007082F04LogY = N3.frac (-161281539347) (938230088429) := rfl
  have hInt4 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-161281539347 : Int) * (-161281539347 : Int) * (880275698833489159688041 : Int) = (26011734934137909186409 : Int) * 938230088429 * 938230088429 := rfl
  have hBridge8 : (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) = N3.frac (26011734934137909186409) (880275698833489159688041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F04LogY ^ 2) = (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) := pow_two q11EdgeS004G007082F04LogY
  have hBridge10 : (q11EdgeS004G007082F04LogY ^ 2) = N3.frac (26011734934137909186409) (880275698833489159688041) := hBridge9.trans hBridge8
  have hInt11 : (774885305956787708334351686372712710368438417681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (682112704216913360308375386256167018788148711451325759188838157618652921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (676610354283850498759688025567707992310315281 : Int) * (26011734934137909186409 : Int) * (682112704216913360308375386256167018788148711451325759188838157618652921 : Int) = (17599809189324661354095891755732772605101933562904128862660990215929 : Int) * 774885305956787708334351686372712710368438417681 * 880275698833489159688041 := rfl
  have hBridge15 : (q11EdgeS004G007082F04LogP2 * (q11EdgeS004G007082F04LogY ^ 2)) = N3.frac (17599809189324661354095891755732772605101933562904128862660990215929) (682112704216913360308375386256167018788148711451325759188838157618652921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (682112704216913360308375386256167018788148711451325759188838157618652921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (682112704216913360308375386256167018788148711451325759188838157618652921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17599809189324661354095891755732772605101933562904128862660990215929 : Int) * 682112704216913360308375386256167018788148711451325759188838157618652921 = (17599809189324661354095891755732772605101933562904128862660990215929 : Int) * 682112704216913360308375386256167018788148711451325759188838157618652921 := rfl
  have hBridge19 : (q11EdgeS004G007082F04LogP2 * (q11EdgeS004G007082F04LogY ^ 2)) = q11EdgeS004G007082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F04LogY ^ 2) 2 q11EdgeS004G007082F04LogP2 q11EdgeS004G007082F04LogP3 q11EdgeS004G007082F04LogP2_exact hBridge19
theorem q11EdgeS004G007082F04LogP4_exact : (q11EdgeS004G007082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G007082F04LogP4 := by
  have hBridge1 : q11EdgeS004G007082F04LogP4 = N3.frac (457801571524117688978309257463979564632610589120727826329889446433429044223147077622108961) (600447237387744496301273015764068095955204437288967056143850227043816582711741718643279013417761) := rfl
  have hBridge2 : q11EdgeS004G007082F04LogP3 = N3.frac (17599809189324661354095891755732772605101933562904128862660990215929) (682112704216913360308375386256167018788148711451325759188838157618652921) := rfl
  have hBridge3 : q11EdgeS004G007082F04LogY = N3.frac (-161281539347) (938230088429) := rfl
  have hInt4 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-161281539347 : Int) * (-161281539347 : Int) * (880275698833489159688041 : Int) = (26011734934137909186409 : Int) * 938230088429 * 938230088429 := rfl
  have hBridge8 : (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) = N3.frac (26011734934137909186409) (880275698833489159688041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F04LogY ^ 2) = (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) := pow_two q11EdgeS004G007082F04LogY
  have hBridge10 : (q11EdgeS004G007082F04LogY ^ 2) = N3.frac (26011734934137909186409) (880275698833489159688041) := hBridge9.trans hBridge8
  have hInt11 : (682112704216913360308375386256167018788148711451325759188838157618652921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (600447237387744496301273015764068095955204437288967056143850227043816582711741718643279013417761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17599809189324661354095891755732772605101933562904128862660990215929 : Int) * (26011734934137909186409 : Int) * (600447237387744496301273015764068095955204437288967056143850227043816582711741718643279013417761 : Int) = (457801571524117688978309257463979564632610589120727826329889446433429044223147077622108961 : Int) * 682112704216913360308375386256167018788148711451325759188838157618652921 * 880275698833489159688041 := rfl
  have hBridge15 : (q11EdgeS004G007082F04LogP3 * (q11EdgeS004G007082F04LogY ^ 2)) = N3.frac (457801571524117688978309257463979564632610589120727826329889446433429044223147077622108961) (600447237387744496301273015764068095955204437288967056143850227043816582711741718643279013417761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (600447237387744496301273015764068095955204437288967056143850227043816582711741718643279013417761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (600447237387744496301273015764068095955204437288967056143850227043816582711741718643279013417761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (457801571524117688978309257463979564632610589120727826329889446433429044223147077622108961 : Int) * 600447237387744496301273015764068095955204437288967056143850227043816582711741718643279013417761 = (457801571524117688978309257463979564632610589120727826329889446433429044223147077622108961 : Int) * 600447237387744496301273015764068095955204437288967056143850227043816582711741718643279013417761 := rfl
  have hBridge19 : (q11EdgeS004G007082F04LogP3 * (q11EdgeS004G007082F04LogY ^ 2)) = q11EdgeS004G007082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F04LogY ^ 2) 3 q11EdgeS004G007082F04LogP3 q11EdgeS004G007082F04LogP4 q11EdgeS004G007082F04LogP3_exact hBridge19
theorem q11EdgeS004G007082F04LogP5_exact : (q11EdgeS004G007082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G007082F04LogP5 := by
  have hBridge1 : q11EdgeS004G007082F04LogP5 = N3.frac (11908213130917126756190086373239961424161438069031841700986428083357430077026015316671866006518554591162258311049) (528559111504134746454578357028807814004709609523002527964197154859235809967533767914550196427841659605137667223968696201) := rfl
  have hBridge2 : q11EdgeS004G007082F04LogP4 = N3.frac (457801571524117688978309257463979564632610589120727826329889446433429044223147077622108961) (600447237387744496301273015764068095955204437288967056143850227043816582711741718643279013417761) := rfl
  have hBridge3 : q11EdgeS004G007082F04LogY = N3.frac (-161281539347) (938230088429) := rfl
  have hInt4 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-161281539347 : Int) * (-161281539347 : Int) * (880275698833489159688041 : Int) = (26011734934137909186409 : Int) * 938230088429 * 938230088429 := rfl
  have hBridge8 : (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) = N3.frac (26011734934137909186409) (880275698833489159688041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F04LogY ^ 2) = (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) := pow_two q11EdgeS004G007082F04LogY
  have hBridge10 : (q11EdgeS004G007082F04LogY ^ 2) = N3.frac (26011734934137909186409) (880275698833489159688041) := hBridge9.trans hBridge8
  have hInt11 : (600447237387744496301273015764068095955204437288967056143850227043816582711741718643279013417761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (528559111504134746454578357028807814004709609523002527964197154859235809967533767914550196427841659605137667223968696201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (457801571524117688978309257463979564632610589120727826329889446433429044223147077622108961 : Int) * (26011734934137909186409 : Int) * (528559111504134746454578357028807814004709609523002527964197154859235809967533767914550196427841659605137667223968696201 : Int) = (11908213130917126756190086373239961424161438069031841700986428083357430077026015316671866006518554591162258311049 : Int) * 600447237387744496301273015764068095955204437288967056143850227043816582711741718643279013417761 * 880275698833489159688041 := rfl
  have hBridge15 : (q11EdgeS004G007082F04LogP4 * (q11EdgeS004G007082F04LogY ^ 2)) = N3.frac (11908213130917126756190086373239961424161438069031841700986428083357430077026015316671866006518554591162258311049) (528559111504134746454578357028807814004709609523002527964197154859235809967533767914550196427841659605137667223968696201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (528559111504134746454578357028807814004709609523002527964197154859235809967533767914550196427841659605137667223968696201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (528559111504134746454578357028807814004709609523002527964197154859235809967533767914550196427841659605137667223968696201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11908213130917126756190086373239961424161438069031841700986428083357430077026015316671866006518554591162258311049 : Int) * 528559111504134746454578357028807814004709609523002527964197154859235809967533767914550196427841659605137667223968696201 = (11908213130917126756190086373239961424161438069031841700986428083357430077026015316671866006518554591162258311049 : Int) * 528559111504134746454578357028807814004709609523002527964197154859235809967533767914550196427841659605137667223968696201 := rfl
  have hBridge19 : (q11EdgeS004G007082F04LogP4 * (q11EdgeS004G007082F04LogY ^ 2)) = q11EdgeS004G007082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F04LogY ^ 2) 4 q11EdgeS004G007082F04LogP4 q11EdgeS004G007082F04LogP5 q11EdgeS004G007082F04LogP4_exact hBridge19
theorem q11EdgeS004G007082F04LogP6_exact : (q11EdgeS004G007082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G007082F04LogP6 := by
  have hBridge1 : q11EdgeS004G007082F04LogP6 = N3.frac (309753283500636793487365522014233367457957430865245709211078274903045044892766725854560413591375147712700239926074950151149866045333041) (465277741254110333514395823012748126165747237826040288995608342136896745422597538148577681965626951836012545151529836028591282231344630661832241) := rfl
  have hBridge2 : q11EdgeS004G007082F04LogP5 = N3.frac (11908213130917126756190086373239961424161438069031841700986428083357430077026015316671866006518554591162258311049) (528559111504134746454578357028807814004709609523002527964197154859235809967533767914550196427841659605137667223968696201) := rfl
  have hBridge3 : q11EdgeS004G007082F04LogY = N3.frac (-161281539347) (938230088429) := rfl
  have hInt4 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-161281539347 : Int) * (-161281539347 : Int) * (880275698833489159688041 : Int) = (26011734934137909186409 : Int) * 938230088429 * 938230088429 := rfl
  have hBridge8 : (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) = N3.frac (26011734934137909186409) (880275698833489159688041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F04LogY ^ 2) = (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) := pow_two q11EdgeS004G007082F04LogY
  have hBridge10 : (q11EdgeS004G007082F04LogY ^ 2) = N3.frac (26011734934137909186409) (880275698833489159688041) := hBridge9.trans hBridge8
  have hInt11 : (528559111504134746454578357028807814004709609523002527964197154859235809967533767914550196427841659605137667223968696201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (465277741254110333514395823012748126165747237826040288995608342136896745422597538148577681965626951836012545151529836028591282231344630661832241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11908213130917126756190086373239961424161438069031841700986428083357430077026015316671866006518554591162258311049 : Int) * (26011734934137909186409 : Int) * (465277741254110333514395823012748126165747237826040288995608342136896745422597538148577681965626951836012545151529836028591282231344630661832241 : Int) = (309753283500636793487365522014233367457957430865245709211078274903045044892766725854560413591375147712700239926074950151149866045333041 : Int) * 528559111504134746454578357028807814004709609523002527964197154859235809967533767914550196427841659605137667223968696201 * 880275698833489159688041 := rfl
  have hBridge15 : (q11EdgeS004G007082F04LogP5 * (q11EdgeS004G007082F04LogY ^ 2)) = N3.frac (309753283500636793487365522014233367457957430865245709211078274903045044892766725854560413591375147712700239926074950151149866045333041) (465277741254110333514395823012748126165747237826040288995608342136896745422597538148577681965626951836012545151529836028591282231344630661832241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (465277741254110333514395823012748126165747237826040288995608342136896745422597538148577681965626951836012545151529836028591282231344630661832241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (465277741254110333514395823012748126165747237826040288995608342136896745422597538148577681965626951836012545151529836028591282231344630661832241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (309753283500636793487365522014233367457957430865245709211078274903045044892766725854560413591375147712700239926074950151149866045333041 : Int) * 465277741254110333514395823012748126165747237826040288995608342136896745422597538148577681965626951836012545151529836028591282231344630661832241 = (309753283500636793487365522014233367457957430865245709211078274903045044892766725854560413591375147712700239926074950151149866045333041 : Int) * 465277741254110333514395823012748126165747237826040288995608342136896745422597538148577681965626951836012545151529836028591282231344630661832241 := rfl
  have hBridge19 : (q11EdgeS004G007082F04LogP5 * (q11EdgeS004G007082F04LogY ^ 2)) = q11EdgeS004G007082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F04LogY ^ 2) 5 q11EdgeS004G007082F04LogP5 q11EdgeS004G007082F04LogP6 q11EdgeS004G007082F04LogP5_exact hBridge19
def q11EdgeS004G007082F04LogPositive : QI := ⟨((523867239281 : Rat) / 137438953472), ((4190937914769 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G007082F04LogPositive_exact : logPos q11EdgeS004G007082F04LogArgument q11EdgeS004G007082F04LogK = q11EdgeS004G007082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G007082F04LogArgument q11EdgeS004G007082F04LogK q11EdgeS004G007082F04LogDown q11EdgeS004G007082F04LogUp q11EdgeS004G007082F04LogY q11EdgeS004G007082F04LogH0 q11EdgeS004G007082F04LogP6 q11EdgeS004G007082F04LogPositive
    q11EdgeS004G007082F04LogDown_exact q11EdgeS004G007082F04LogUp_exact q11EdgeS004G007082F04LogY_exact q11EdgeS004G007082F04LogH0_exact q11EdgeS004G007082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F04LogDown = N3.frac (388474274541) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G007082F04LogUp = N3.frac (776948549083) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082F04LogY = N3.frac (-161281539347) (938230088429) := rfl
  have hBridge7 : q11EdgeS004G007082F04LogH0 = N3.frac (1849823636393469461599967265919434929708851369384480542615561163273257861977790069201200901759020686826713356865974540865228) (1831457321361826896465114007104819075526318796997203759395943141587252081537504505823916430622471350531802016931051532336465) := rfl
  have hBridge8 : q11EdgeS004G007082F04LogP6 = N3.frac (309753283500636793487365522014233367457957430865245709211078274903045044892766725854560413591375147712700239926074950151149866045333041) (465277741254110333514395823012748126165747237826040288995608342136896745422597538148577681965626951836012545151529836028591282231344630661832241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (388474274541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388474274540 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G007082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (938230088429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 938230088428 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-161281539347 : Int) * 1 < (0 : Int) * 938230088429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161281539346 rfl
  have hBridge16 : q11EdgeS004G007082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G007082F04LogY) = N3.frac (161281539347) (938230088429) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-161281539347) (938230088429))
  have hInt18 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1831457321361826896465114007104819075526318796997203759395943141587252081537504505823916430622471350531802016931051532336465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1718328364575246319775454542399520935503104114623531382843786973355263587880047170779159058206027338723971662521941034379997509931263485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-161281539347 : Int) * (1849823636393469461599967265919434929708851369384480542615561163273257861977790069201200901759020686826713356865974540865228 : Int) * (1718328364575246319775454542399520935503104114623531382843786973355263587880047170779159058206027338723971662521941034379997509931263485 : Int) = (-298342403598003966144878026172297356747844291385557929805007538048941029179448044285979336096699376414629534836070125518055529106126116 : Int) * 938230088429 * 1831457321361826896465114007104819075526318796997203759395943141587252081537504505823916430622471350531802016931051532336465 := rfl
  have hBridge22 : (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogH0) = N3.frac (-298342403598003966144878026172297356747844291385557929805007538048941029179448044285979336096699376414629534836070125518055529106126116) (1718328364575246319775454542399520935503104114623531382843786973355263587880047170779159058206027338723971662521941034379997509931263485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1718328364575246319775454542399520935503104114623531382843786973355263587880047170779159058206027338723971662521941034379997509931263485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1718328364575246319775454542399520935503104114623531382843786973355263587880047170779159058206027338723971662521941034379997509931263485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-298342403598003966144878026172297356747844291385557929805007538048941029179448044285979336096699376414629534836070125518055529106126116 : Int) * (1718328364575246319775454542399520935503104114623531382843786973355263587880047170779159058206027338723971662521941034379997509931263485 : Int) = (-596684807196007932289756052344594713495688582771115859610015076097882058358896088571958672193398752829259069672140251036111058212252232 : Int) * 1 * 1718328364575246319775454542399520935503104114623531382843786973355263587880047170779159058206027338723971662521941034379997509931263485 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogH0)) = N3.frac (-596684807196007932289756052344594713495688582771115859610015076097882058358896088571958672193398752829259069672140251036111058212252232) (1718328364575246319775454542399520935503104114623531382843786973355263587880047170779159058206027338723971662521941034379997509931263485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (465277741254110333514395823012748126165747237826040288995608342136896745422597538148577681965626951836012545151529836028591282231344630661832241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (436537576320889319572934275369758907606793079656388274063266330435750720281485989192017739491186013559527774144273193261737068900212969261425208268593239389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161281539347 : Int) * (309753283500636793487365522014233367457957430865245709211078274903045044892766725854560413591375147712700239926074950151149866045333041 : Int) * (436537576320889319572934275369758907606793079656388274063266330435750720281485989192017739491186013559527774144273193261737068900212969261425208268593239389 : Int) = (49957486380770398908388455786109773547710870754344158104949441122072342017986138091604647544025964465663800797253597444073740717884160137760664227 : Int) * 938230088429 * 465277741254110333514395823012748126165747237826040288995608342136896745422597538148577681965626951836012545151529836028591282231344630661832241 := rfl
  have hBridge32 : ((-q11EdgeS004G007082F04LogY) * q11EdgeS004G007082F04LogP6) = N3.frac (49957486380770398908388455786109773547710870754344158104949441122072342017986138091604647544025964465663800797253597444073740717884160137760664227) (436537576320889319572934275369758907606793079656388274063266330435750720281485989192017739491186013559527774144273193261737068900212969261425208268593239389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (938230088429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-161281539347 : Int) * (-161281539347 : Int) * (880275698833489159688041 : Int) = (26011734934137909186409 : Int) * 938230088429 * 938230088429 := rfl
  have hBridge37 : (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) = N3.frac (26011734934137909186409) (880275698833489159688041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G007082F04LogY ^ 2) = (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogY) := pow_two q11EdgeS004G007082F04LogY
  have hBridge39 : (q11EdgeS004G007082F04LogY ^ 2) = N3.frac (26011734934137909186409) (880275698833489159688041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 880275698833489159688041 - (26011734934137909186409 : Int) * 1) * (880275698833489159688041 : Int) = (854263963899351250501632 : Int) * 1 * 880275698833489159688041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G007082F04LogY ^ 2)) = N3.frac (854263963899351250501632) (880275698833489159688041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (436537576320889319572934275369758907606793079656388274063266330435750720281485989192017739491186013559527774144273193261737068900212969261425208268593239389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (880275698833489159688041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (423638095238885857513915456982144590929621092501802805901331319361576491587727392090705648509400456041381805722157329903101037654881114806628339167661129728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (854263963899351250501632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (49957486380770398908388455786109773547710870754344158104949441122072342017986138091604647544025964465663800797253597444073740717884160137760664227 : Int) * 880275698833489159688041 * (423638095238885857513915456982144590929621092501802805901331319361576491587727392090705648509400456041381805722157329903101037654881114806628339167661129728 : Int) = (49957486380770398908388455786109773547710870754344158104949441122072342017986138091604647544025964465663800797253597444073740717884160137760664227 : Int) * 436537576320889319572934275369758907606793079656388274063266330435750720281485989192017739491186013559527774144273193261737068900212969261425208268593239389 * (854263963899351250501632 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G007082F04LogY) * q11EdgeS004G007082F04LogP6) / ((1 : Rat) - (q11EdgeS004G007082F04LogY ^ 2))) = N3.frac (49957486380770398908388455786109773547710870754344158104949441122072342017986138091604647544025964465663800797253597444073740717884160137760664227) (423638095238885857513915456982144590929621092501802805901331319361576491587727392090705648509400456041381805722157329903101037654881114806628339167661129728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (423638095238885857513915456982144590929621092501802805901331319361576491587727392090705648509400456041381805722157329903101037654881114806628339167661129728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (211819047619442928756957728491072295464810546250901402950665659680788245793863696045352824254700228020690902861078664951550518827440557403314169583830564864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (49957486380770398908388455786109773547710870754344158104949441122072342017986138091604647544025964465663800797253597444073740717884160137760664227 : Int) * (211819047619442928756957728491072295464810546250901402950665659680788245793863696045352824254700228020690902861078664951550518827440557403314169583830564864 : Int) = (49957486380770398908388455786109773547710870754344158104949441122072342017986138091604647544025964465663800797253597444073740717884160137760664227 : Int) * 1 * 423638095238885857513915456982144590929621092501802805901331319361576491587727392090705648509400456041381805722157329903101037654881114806628339167661129728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G007082F04LogY) * q11EdgeS004G007082F04LogP6) / ((1 : Rat) - (q11EdgeS004G007082F04LogY ^ 2)))) = N3.frac (49957486380770398908388455786109773547710870754344158104949441122072342017986138091604647544025964465663800797253597444073740717884160137760664227) (211819047619442928756957728491072295464810546250901402950665659680788245793863696045352824254700228020690902861078664951550518827440557403314169583830564864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G007082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G007082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G007082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G007082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((776948549083 : Int) * 549755813888 - (388474274541 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G007082F04LogUp - q11EdgeS004G007082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (776948549082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (388474274541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (776948549082 : Int) = (1 : Int) * 1099511627776 * (388474274541 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G007082F04LogUp - q11EdgeS004G007082F04LogDown) / q11EdgeS004G007082F04LogDown) = N3.frac (1) (776948549082) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1718328364575246319775454542399520935503104114623531382843786973355263587880047170779159058206027338723971662521941034379997509931263485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (211819047619442928756957728491072295464810546250901402950665659680788245793863696045352824254700228020690902861078664951550518827440557403314169583830564864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (244651000000456582714286176407188501261856180919791120408018836931310423891912568932382512014178763363897992804545858019040849245693843800827865869324302417920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-596684807196007932289756052344594713495688582771115859610015076097882058358896088571958672193398752829259069672140251036111058212252232 : Int) * 211819047619442928756957728491072295464810546250901402950665659680788245793863696045352824254700228020690902861078664951550518827440557403314169583830564864 - (49957486380770398908388455786109773547710870754344158104949441122072342017986138091604647544025964465663800797253597444073740717884160137760664227 : Int) * 1718328364575246319775454542399520935503104114623531382843786973355263587880047170779159058206027338723971662521941034379997509931263485) * (244651000000456582714286176407188501261856180919791120408018836931310423891912568932382512014178763363897992804545858019040849245693843800827865869324302417920 : Int) = (-84954388156664543690512742688719373189828139532167737056068149408692482025265935550683880255160406333213738619003327521602304927728107298101819712049985789289 : Int) * 1718328364575246319775454542399520935503104114623531382843786973355263587880047170779159058206027338723971662521941034379997509931263485 * 211819047619442928756957728491072295464810546250901402950665659680788245793863696045352824254700228020690902861078664951550518827440557403314169583830564864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082F04LogY) * q11EdgeS004G007082F04LogP6) / ((1 : Rat) - (q11EdgeS004G007082F04LogY ^ 2))))) = N3.frac (-84954388156664543690512742688719373189828139532167737056068149408692482025265935550683880255160406333213738619003327521602304927728107298101819712049985789289) (244651000000456582714286176407188501261856180919791120408018836931310423891912568932382512014178763363897992804545858019040849245693843800827865869324302417920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G007082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (244651000000456582714286176407188501261856180919791120408018836931310423891912568932382512014178763363897992804545858019040849245693843800827865869324302417920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (23331737518354089995792977944105959058938615886668312111665614789134065999213463681448222352426410995855139999823175241378865170068153743822847926075392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-84954388156664543690512742688719373189828139532167737056068149408692482025265935550683880255160406333213738619003327521602304927728107298101819712049985789289 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 244651000000456582714286176407188501261856180919791120408018836931310423891912568932382512014178763363897992804545858019040849245693843800827865869324302417920) * (23331737518354089995792977944105959058938615886668312111665614789134065999213463681448222352426410995855139999823175241378865170068153743822847926075392000000000000000000000 : Int) = (88932086665369168262592056345404113350517105581403514455070716026446993611072491522802533120825765129175166297862424904524709822163034114454176347335062658226871302635133159 : Int) * 244651000000456582714286176407188501261856180919791120408018836931310423891912568932382512014178763363897992804545858019040849245693843800827865869324302417920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082F04LogY) * q11EdgeS004G007082F04LogP6) / ((1 : Rat) - (q11EdgeS004G007082F04LogY ^ 2))))) + ((q11EdgeS004G007082F04LogK : Rat) * L2.lo)) = N3.frac (88932086665369168262592056345404113350517105581403514455070716026446993611072491522802533120825765129175166297862424904524709822163034114454176347335062658226871302635133159) (23331737518354089995792977944105959058938615886668312111665614789134065999213463681448222352426410995855139999823175241378865170068153743822847926075392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1718328364575246319775454542399520935503104114623531382843786973355263587880047170779159058206027338723971662521941034379997509931263485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (211819047619442928756957728491072295464810546250901402950665659680788245793863696045352824254700228020690902861078664951550518827440557403314169583830564864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (244651000000456582714286176407188501261856180919791120408018836931310423891912568932382512014178763363897992804545858019040849245693843800827865869324302417920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-596684807196007932289756052344594713495688582771115859610015076097882058358896088571958672193398752829259069672140251036111058212252232 : Int) * 211819047619442928756957728491072295464810546250901402950665659680788245793863696045352824254700228020690902861078664951550518827440557403314169583830564864 + (49957486380770398908388455786109773547710870754344158104949441122072342017986138091604647544025964465663800797253597444073740717884160137760664227 : Int) * 1718328364575246319775454542399520935503104114623531382843786973355263587880047170779159058206027338723971662521941034379997509931263485) * (244651000000456582714286176407188501261856180919791120408018836931310423891912568932382512014178763363897992804545858019040849245693843800827865869324302417920 : Int) = (-84954388041262750150933121210342040323914562636955625613533144186259273033278825489135901263553670506513760703319947679946494831917766239789409793822851424919 : Int) * 1718328364575246319775454542399520935503104114623531382843786973355263587880047170779159058206027338723971662521941034379997509931263485 * 211819047619442928756957728491072295464810546250901402950665659680788245793863696045352824254700228020690902861078664951550518827440557403314169583830564864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F04LogY) * q11EdgeS004G007082F04LogP6) / ((1 : Rat) - (q11EdgeS004G007082F04LogY ^ 2))))) = N3.frac (-84954388041262750150933121210342040323914562636955625613533144186259273033278825489135901263553670506513760703319947679946494831917766239789409793822851424919) (244651000000456582714286176407188501261856180919791120408018836931310423891912568932382512014178763363897992804545858019040849245693843800827865869324302417920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (244651000000456582714286176407188501261856180919791120408018836931310423891912568932382512014178763363897992804545858019040849245693843800827865869324302417920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (776948549082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (244651000000456582714286176407188501261856180919791120408018836931310423891912568932382512014178763363897992804545858019040849245693843800827865869324302417920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-84954388041262750150933121210342040323914562636955625613533144186259273033278825489135901263553670506513760703319947679946494831917766239789409793822851424919 : Int) * 776948549082 + (1 : Int) * 244651000000456582714286176407188501261856180919791120408018836931310423891912568932382512014178763363897992804545858019040849245693843800827865869324302417920) * (244651000000456582714286176407188501261856180919791120408018836931310423891912568932382512014178763363897992804545858019040849245693843800827865869324302417920 : Int) = (-84954388040947863148068487701026629750127230891502690894438057140228607624111820454494645815257827733463006661724155779711295445246726199609518087112067998359 : Int) * 244651000000456582714286176407188501261856180919791120408018836931310423891912568932382512014178763363897992804545858019040849245693843800827865869324302417920 * 776948549082 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F04LogY) * q11EdgeS004G007082F04LogP6) / ((1 : Rat) - (q11EdgeS004G007082F04LogY ^ 2))))) + ((q11EdgeS004G007082F04LogUp - q11EdgeS004G007082F04LogDown) / q11EdgeS004G007082F04LogDown)) = N3.frac (-84954388040947863148068487701026629750127230891502690894438057140228607624111820454494645815257827733463006661724155779711295445246726199609518087112067998359) (244651000000456582714286176407188501261856180919791120408018836931310423891912568932382512014178763363897992804545858019040849245693843800827865869324302417920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G007082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (244651000000456582714286176407188501261856180919791120408018836931310423891912568932382512014178763363897992804545858019040849245693843800827865869324302417920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23331737518354089995792977944105959058938615886668312111665614789134065999213463681448222352426410995855139999823175241378865170068153743822847926075392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-84954388040947863148068487701026629750127230891502690894438057140228607624111820454494645815257827733463006661724155779711295445246726199609518087112067998359 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 244651000000456582714286176407188501261856180919791120408018836931310423891912568932382512014178763363897992804545858019040849245693843800827865869324302417920) * (23331737518354089995792977944105959058938615886668312111665614789134065999213463681448222352426410995855139999823175241378865170068153743822847926075392000000000000000000000 : Int) = (88932086676404770884043640301902782301168906280552472391281465590997643361171886141578577678707507035660249594577612389463750715651789936312253083824557063375851175836116761 : Int) * 244651000000456582714286176407188501261856180919791120408018836931310423891912568932382512014178763363897992804545858019040849245693843800827865869324302417920 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F04LogY) * q11EdgeS004G007082F04LogP6) / ((1 : Rat) - (q11EdgeS004G007082F04LogY ^ 2))))) + ((q11EdgeS004G007082F04LogUp - q11EdgeS004G007082F04LogDown) / q11EdgeS004G007082F04LogDown)) + ((q11EdgeS004G007082F04LogK : Rat) * L2.hi)) = N3.frac (88932086676404770884043640301902782301168906280552472391281465590997643361171886141578577678707507035660249594577612389463750715651789936312253083824557063375851175836116761) (23331737518354089995792977944105959058938615886668312111665614789134065999213463681448222352426410995855139999823175241378865170068153743822847926075392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23331737518354089995792977944105959058938615886668312111665614789134065999213463681448222352426410995855139999823175241378865170068153743822847926075392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4190937914248 : Int) * 23331737518354089995792977944105959058938615886668312111665614789134065999213463681448222352426410995855139999823175241378865170068153743822847926075392000000000000000000000 ≤ (88932086665369168262592056345404113350517105581403514455070716026446993611072491522802533120825765129175166297862424904524709822163034114454176347335062658226871302635133159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3660459477123601506291182977192244403299942123380481834439718304539921724261735410015421582493000389237341163589944785891069293411324106036862146995607864016777858603024384 rfl
  have hInt115 : (88932086665369168262592056345404113350517105581403514455070716026446993611072491522802533120825765129175166297862424904524709822163034114454176347335062658226871302635133159 : Int) * 1099511627776 < ((4190937914248 : Int)+1) * 23331737518354089995792977944105959058938615886668312111665614789134065999213463681448222352426410995855139999823175241378865170068153743822847926075392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19671278041230488489501794966913714655638673763287830277225896484594144274951728271432800769933410606617798836233230455487795876656829637785985779079784135983222141396975615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082F04LogY) * q11EdgeS004G007082F04LogP6) / ((1 : Rat) - (q11EdgeS004G007082F04LogY ^ 2))))) + ((q11EdgeS004G007082F04LogK : Rat) * L2.lo))) = N3.frac (4190937914248) 1099511627776 := root129_rdn_cert (4190937914248 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23331737518354089995792977944105959058938615886668312111665614789134065999213463681448222352426410995855139999823175241378865170068153743822847926075392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4190937914769 : Int)-1) * 23331737518354089995792977944105959058938615886668312111665614789134065999213463681448222352426410995855139999823175241378865170068153743822847926075392000000000000000000000 < (88932086676404770884043640301902782301168906280552472391281465590997643361171886141578577678707507035660249594577612389463750715651789936312253083824557063375851175836116761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4930351734320615677320523550604736662025279393093010876488120685058597215884345688200092430486788778828726681887156200932534102142010708437749916391464033092337697906753535 rfl
  have hInt119 : (88932086676404770884043640301902782301168906280552472391281465590997643361171886141578577678707507035660249594577612389463750715651789936312253083824557063375851175836116761 : Int) * 1099511627776 ≤ (4190937914769 : Int) * 23331737518354089995792977944105959058938615886668312111665614789134065999213463681448222352426410995855139999823175241378865170068153743822847926075392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18401385784033474318472454393501222396913336493575301235177494104075468783329117993248129921939622217026413317936019040446331067926143035385098009683927966907662302093246464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F04LogY) * q11EdgeS004G007082F04LogP6) / ((1 : Rat) - (q11EdgeS004G007082F04LogY ^ 2))))) + ((q11EdgeS004G007082F04LogUp - q11EdgeS004G007082F04LogDown) / q11EdgeS004G007082F04LogDown)) + ((q11EdgeS004G007082F04LogK : Rat) * L2.hi))) = N3.frac (4190937914769) 1099511627776 := root129_rup_cert (4190937914769 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G007082F04LogPositive.lo = N3.frac (523867239281) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G007082F04LogPositive.hi = N3.frac (4190937914769) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4190937914248 : Int) * 137438953472 = (523867239281 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082F04LogY) * q11EdgeS004G007082F04LogP6) / ((1 : Rat) - (q11EdgeS004G007082F04LogY ^ 2))))) + ((q11EdgeS004G007082F04LogK : Rat) * L2.lo))) = q11EdgeS004G007082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4190937914769 : Int) * 1099511627776 = (4190937914769 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G007082F04LogY * q11EdgeS004G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F04LogY) * q11EdgeS004G007082F04LogP6) / ((1 : Rat) - (q11EdgeS004G007082F04LogY ^ 2))))) + ((q11EdgeS004G007082F04LogUp - q11EdgeS004G007082F04LogDown) / q11EdgeS004G007082F04LogDown)) + ((q11EdgeS004G007082F04LogK : Rat) * L2.hi))) = q11EdgeS004G007082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G007082F04LogValue : QI := ⟨((523867239281 : Rat) / 137438953472), ((4190937914769 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G007082F04LogValue_exact : logI q11EdgeS004G007082F04LogArgument = q11EdgeS004G007082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G007082F04LogArgument q11EdgeS004G007082F04LogK q11EdgeS004G007082F04LogPositive q11EdgeS004G007082F04LogValue q11EdgeS004G007082F04LogK_exact q11EdgeS004G007082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F04LogArgument = N3.frac (2149241227388411358128339035308110537868281) (47523974624823898854523964213232025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (47523974624823898854523964213232025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47523974624823898854523964213232024999999 rfl
  have hInt7 : (0 : Int) * 47523974624823898854523964213232025000000 < (2149241227388411358128339035308110537868281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2149241227388411358128339035308110537868280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G007082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082F04LogPositive.lo = N3.frac (523867239281) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G007082F04LogPositive.hi = N3.frac (4190937914769) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G007082F04LogValue.lo = N3.frac (523867239281) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G007082F04LogValue.hi = N3.frac (4190937914769) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (523867239281 : Int) * 137438953472 = (523867239281 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G007082F04LogPositive.lo = q11EdgeS004G007082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4190937914769 : Int) * 1099511627776 = (4190937914769 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G007082F04LogPositive.hi = q11EdgeS004G007082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G007082F04AtanMagnitude : Rat := ((1459576146841844636341 : Rat) / 137399777870000000000)
def q11EdgeS004G007082F04AtanReduced : Rat := ((137399777870000000000 : Rat) / 1459576146841844636341)
def q11EdgeS004G007082F04AtanRatio : Rat := ((137399777870000000000 : Rat) / 1459576146841844636341)
def q11EdgeS004G007082F04AtanDown : Rat := ((103504468573 : Rat) / 1099511627776)
def q11EdgeS004G007082F04AtanUp : Rat := ((51752234287 : Rat) / 549755813888)
def q11EdgeS004G007082F04AtanIndex : Nat := 0
theorem q11EdgeS004G007082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G007082F04AtanArgument = q11EdgeS004G007082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G007082F04AtanArgument = N3.frac (1459576146841844636341) (137399777870000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (0 : Int) * 137399777870000000000 ≤ (1459576146841844636341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1459576146841844636341 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G007082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G007082F04AtanMagnitude = N3.frac (1459576146841844636341) (137399777870000000000) := rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1459576146841844636341 : Int) * 137399777870000000000 = (1459576146841844636341 : Int) * 137399777870000000000 := rfl
  have hBridge11 : q11EdgeS004G007082F04AtanArgument = q11EdgeS004G007082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G007082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G007082F04AtanMagnitude = q11EdgeS004G007082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G007082F04AtanMagnitude = N3.frac (1459576146841844636341) (137399777870000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (1 : Int) * 137399777870000000000 < (1459576146841844636341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1322176368971844636340 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G007082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1459576146841844636341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1459576146841844636341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 137399777870000000000 * (1459576146841844636341 : Int) = (137399777870000000000 : Int) * 1 * (1459576146841844636341 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G007082F04AtanMagnitude) = N3.frac (137399777870000000000) (1459576146841844636341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G007082F04AtanReduced = N3.frac (137399777870000000000) (1459576146841844636341) := rfl
  have hInt14 : (1459576146841844636341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1459576146841844636341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (137399777870000000000 : Int) * 1459576146841844636341 = (137399777870000000000 : Int) * 1459576146841844636341 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G007082F04AtanMagnitude) = q11EdgeS004G007082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G007082F04AtanIndex_exact : atIdx q11EdgeS004G007082F04AtanReduced = q11EdgeS004G007082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G007082F04AtanReduced = N3.frac (137399777870000000000) (1459576146841844636341) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1459576146841844636341 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1459576146841844636340 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (137399777870000000000 : Int) * 8 < (1 : Int) * 1459576146841844636341 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360377923881844636340 rfl
  have hBridge13 : q11EdgeS004G007082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G007082F04AtanIndex]
theorem q11EdgeS004G007082F04AtanRatio_exact : (q11EdgeS004G007082F04AtanReduced - (q11EdgeS004G007082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G007082F04AtanReduced * ((q11EdgeS004G007082F04AtanIndex : Rat) / 4)) = q11EdgeS004G007082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G007082F04AtanReduced = N3.frac (137399777870000000000) (1459576146841844636341) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G007082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G007082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G007082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G007082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1459576146841844636341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1459576146841844636341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((137399777870000000000 : Int) * 1 - (0 : Int) * 1459576146841844636341) * (1459576146841844636341 : Int) = (137399777870000000000 : Int) * 1459576146841844636341 * 1 := rfl
  have hBridge16 : (q11EdgeS004G007082F04AtanReduced - ((q11EdgeS004G007082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (137399777870000000000) (1459576146841844636341) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1459576146841844636341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137399777870000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1459576146841844636341 * 1 := rfl
  have hBridge22 : (q11EdgeS004G007082F04AtanReduced * ((q11EdgeS004G007082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G007082F04AtanReduced * ((q11EdgeS004G007082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1459576146841844636341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1459576146841844636341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137399777870000000000 : Int) * 1 * (1459576146841844636341 : Int) = (137399777870000000000 : Int) * 1459576146841844636341 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082F04AtanReduced - ((q11EdgeS004G007082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082F04AtanReduced * ((q11EdgeS004G007082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (137399777870000000000) (1459576146841844636341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G007082F04AtanRatio = N3.frac (137399777870000000000) (1459576146841844636341) := rfl
  have hInt35 : (1459576146841844636341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1459576146841844636341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (137399777870000000000 : Int) * 1459576146841844636341 = (137399777870000000000 : Int) * 1459576146841844636341 := rfl
  have hBridge38 : ((q11EdgeS004G007082F04AtanReduced - ((q11EdgeS004G007082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082F04AtanReduced * ((q11EdgeS004G007082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G007082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G007082F04AtanDown_exact : rdn q11EdgeS004G007082F04AtanRatio = q11EdgeS004G007082F04AtanDown := by
  have hBridge1 : q11EdgeS004G007082F04AtanRatio = N3.frac (137399777870000000000) (1459576146841844636341) := rfl
  have hInt2 : 0 < (1459576146841844636341 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (103504468573 : Int) * 1459576146841844636341 ≤ (137399777870000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1212380753614351788607 rfl
  have hInt4 : (137399777870000000000 : Int) * 1099511627776 < ((103504468573 : Int)+1) * 1459576146841844636341 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247195393227492847733 rfl
  have hBridge5 : (rdn q11EdgeS004G007082F04AtanRatio) = N3.frac (103504468573) 1099511627776 := root129_rdn_cert (103504468573 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082F04AtanDown = N3.frac (103504468573) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103504468573 : Int) * 1099511627776 = (103504468573 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G007082F04AtanRatio) = q11EdgeS004G007082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G007082F04AtanUp_exact : rup q11EdgeS004G007082F04AtanRatio = q11EdgeS004G007082F04AtanUp := by
  have hBridge1 : q11EdgeS004G007082F04AtanRatio = N3.frac (137399777870000000000) (1459576146841844636341) := rfl
  have hInt2 : 0 < (1459576146841844636341 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((103504468574 : Int)-1) * 1459576146841844636341 < (137399777870000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1212380753614351788606 rfl
  have hInt4 : (137399777870000000000 : Int) * 1099511627776 ≤ (103504468574 : Int) * 1459576146841844636341 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247195393227492847734 rfl
  have hBridge5 : (rup q11EdgeS004G007082F04AtanRatio) = N3.frac (103504468574) 1099511627776 := root129_rup_cert (103504468574 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082F04AtanUp = N3.frac (51752234287) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103504468574 : Int) * 549755813888 = (51752234287 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G007082F04AtanRatio) = q11EdgeS004G007082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G007082F04AtanH0 : Rat := ((811018670416650267355799499740936051623488007587332603125181376327891513606523337872238625550766765810845321576032107430023 : Rat) / (315 * 2 ^ 400))
def q11EdgeS004G007082F04AtanH1 : Rat := ((223093637271250024024707374158525685106247791986890644213213085869626643958495491006712701239706673 : Rat) / (315 * 2 ^ 320))
def q11EdgeS004G007082F04AtanH2 : Rat := ((110611606627625518399241402493403511458291641815687648086571561650259386583 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G007082F04AtanH3 : Rat := ((13063512030008288046828607850480208258458762248109 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G007082F04AtanH4 : Rat := ((1200160494602700783623725 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G007082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082F04AtanP1 : Rat := ((10713175014579144656329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G007082F04AtanP2 : Rat := ((114772118893002856319686328060166435519756241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G007082F04AtanP3 : Rat := ((1229573796494825199107134833237662249913179703985392540683797899289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G007082F04AtanP4 : Rat := ((13172639275189583197174271329334610540188191104133568957587880243899081450088220058450081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G007082F04AtanP5 : Rat := ((141120789959024976467017197826132361297513662792203174055064115183418321009304549451291148507958530453147212649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G007082F04AtanP6 : Rat := ((1511851721026697813090083152847134316948092024827966329058178440729878260056674035018475625938088906326776160455683375192049386705521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G007082F04AtanH6_exact : hsum (-q11EdgeS004G007082F04AtanDown ^ 2) 6 0 = q11EdgeS004G007082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G007082F04AtanDown = N3.frac (103504468573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103504468573 : Int) * (103504468573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10713175014579144656329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F04AtanDown ^ 2) = (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) := pow_two q11EdgeS004G007082F04AtanDown
  have hBridge8 : (q11EdgeS004G007082F04AtanDown ^ 2) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F04AtanDown ^ 2)) = N3.frac (-10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G007082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G007082F04AtanH5_exact : hsum (-q11EdgeS004G007082F04AtanDown ^ 2) 5 1 = q11EdgeS004G007082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G007082F04AtanDown = N3.frac (103504468573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103504468573 : Int) * (103504468573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10713175014579144656329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F04AtanDown ^ 2) = (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) := pow_two q11EdgeS004G007082F04AtanDown
  have hBridge8 : (q11EdgeS004G007082F04AtanDown ^ 2) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F04AtanDown ^ 2)) = N3.frac (-10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10713175014579144656329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F04AtanDown ^ 2)) * q11EdgeS004G007082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082F04AtanDown ^ 2)) * q11EdgeS004G007082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082F04AtanDown ^ 2)) * q11EdgeS004G007082F04AtanH6)) = q11EdgeS004G007082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F04AtanDown ^ 2) 5 0 q11EdgeS004G007082F04AtanH6 q11EdgeS004G007082F04AtanH5 q11EdgeS004G007082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_162164174cd6606c : q11EdgeS004G007082F04AtanH4 = N3.frac (1200160494602700783623725) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G007082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F04AtanH4_exact : hsum (-q11EdgeS004G007082F04AtanDown ^ 2) 4 2 = q11EdgeS004G007082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G007082F04AtanDown = N3.frac (103504468573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103504468573 : Int) * (103504468573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10713175014579144656329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F04AtanDown ^ 2) = (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) := pow_two q11EdgeS004G007082F04AtanDown
  have hBridge8 : (q11EdgeS004G007082F04AtanDown ^ 2) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F04AtanDown ^ 2)) = N3.frac (-10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F04AtanH4 = N3.frac (1200160494602700783623725) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_162164174cd6606c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-10713175014579144656329 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-973925001325376786939 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F04AtanDown ^ 2)) * q11EdgeS004G007082F04AtanH5) = N3.frac (-973925001325376786939) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-973925001325376786939 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1200160494602700783623725 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082F04AtanDown ^ 2)) * q11EdgeS004G007082F04AtanH5)) = N3.frac (1200160494602700783623725) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1200160494602700783623725 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1200160494602700783623725 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082F04AtanDown ^ 2)) * q11EdgeS004G007082F04AtanH5)) = q11EdgeS004G007082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F04AtanDown ^ 2) 4 1 q11EdgeS004G007082F04AtanH5 q11EdgeS004G007082F04AtanH4 q11EdgeS004G007082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ce833b8246b189d1 : q11EdgeS004G007082F04AtanH3 = N3.frac (13063512030008288046828607850480208258458762248109) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G007082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F04AtanH3_exact : hsum (-q11EdgeS004G007082F04AtanDown ^ 2) 3 3 = q11EdgeS004G007082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G007082F04AtanDown = N3.frac (103504468573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103504468573 : Int) * (103504468573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10713175014579144656329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F04AtanDown ^ 2) = (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) := pow_two q11EdgeS004G007082F04AtanDown
  have hBridge8 : (q11EdgeS004G007082F04AtanDown ^ 2) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F04AtanDown ^ 2)) = N3.frac (-10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F04AtanH3 = N3.frac (13063512030008288046828607850480208258458762248109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ce833b8246b189d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F04AtanH4 = N3.frac (1200160494602700783623725) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_162164174cd6606c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-10713175014579144656329 : Int) * (1200160494602700783623725 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-12857529424262602429222234852334131206375805525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F04AtanDown ^ 2)) * q11EdgeS004G007082F04AtanH4) = N3.frac (-12857529424262602429222234852334131206375805525) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-12857529424262602429222234852334131206375805525 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13063512030008288046828607850480208258458762248109 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082F04AtanDown ^ 2)) * q11EdgeS004G007082F04AtanH4)) = N3.frac (13063512030008288046828607850480208258458762248109) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13063512030008288046828607850480208258458762248109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13063512030008288046828607850480208258458762248109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082F04AtanDown ^ 2)) * q11EdgeS004G007082F04AtanH4)) = q11EdgeS004G007082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F04AtanDown ^ 2) 3 2 q11EdgeS004G007082F04AtanH4 q11EdgeS004G007082F04AtanH3 q11EdgeS004G007082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7a7b4ca27c9755de : q11EdgeS004G007082F04AtanH2 = N3.frac (110611606627625518399241402493403511458291641815687648086571561650259386583) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G007082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F04AtanH2_exact : hsum (-q11EdgeS004G007082F04AtanDown ^ 2) 2 4 = q11EdgeS004G007082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G007082F04AtanDown = N3.frac (103504468573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103504468573 : Int) * (103504468573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10713175014579144656329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F04AtanDown ^ 2) = (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) := pow_two q11EdgeS004G007082F04AtanDown
  have hBridge8 : (q11EdgeS004G007082F04AtanDown ^ 2) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F04AtanDown ^ 2)) = N3.frac (-10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F04AtanH2 = N3.frac (110611606627625518399241402493403511458291641815687648086571561650259386583) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a7b4ca27c9755de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F04AtanH3 = N3.frac (13063512030008288046828607850480208258458762248109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ce833b8246b189d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-10713175014579144656329 : Int) * (13063512030008288046828607850480208258458762248109 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-139951690682538872901268010680071007767968737495269255017925806235131861 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F04AtanDown ^ 2)) * q11EdgeS004G007082F04AtanH3) = N3.frac (-139951690682538872901268010680071007767968737495269255017925806235131861) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-139951690682538872901268010680071007767968737495269255017925806235131861 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110611606627625518399241402493403511458291641815687648086571561650259386583 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082F04AtanDown ^ 2)) * q11EdgeS004G007082F04AtanH3)) = N3.frac (110611606627625518399241402493403511458291641815687648086571561650259386583) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110611606627625518399241402493403511458291641815687648086571561650259386583 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110611606627625518399241402493403511458291641815687648086571561650259386583 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082F04AtanDown ^ 2)) * q11EdgeS004G007082F04AtanH3)) = q11EdgeS004G007082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F04AtanDown ^ 2) 2 3 q11EdgeS004G007082F04AtanH3 q11EdgeS004G007082F04AtanH2 q11EdgeS004G007082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d7f8fece79b329d6 : q11EdgeS004G007082F04AtanH1 = N3.frac (223093637271250024024707374158525685106247791986890644213213085869626643958495491006712701239706673) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G007082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F04AtanH1_exact : hsum (-q11EdgeS004G007082F04AtanDown ^ 2) 1 5 = q11EdgeS004G007082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G007082F04AtanDown = N3.frac (103504468573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103504468573 : Int) * (103504468573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10713175014579144656329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F04AtanDown ^ 2) = (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) := pow_two q11EdgeS004G007082F04AtanDown
  have hBridge8 : (q11EdgeS004G007082F04AtanDown ^ 2) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F04AtanDown ^ 2)) = N3.frac (-10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F04AtanH1 = N3.frac (223093637271250024024707374158525685106247791986890644213213085869626643958495491006712701239706673) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7f8fece79b329d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F04AtanH2 = N3.frac (110611606627625518399241402493403511458291641815687648086571561650259386583) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a7b4ca27c9755de
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-10713175014579144656329 : Int) * (110611606627625518399241402493403511458291641815687648086571561650259386583 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-1185001500445534626769904989277286927036182860557896631226282951706427248471766745698317888633807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F04AtanDown ^ 2)) * q11EdgeS004G007082F04AtanH2) = N3.frac (-1185001500445534626769904989277286927036182860557896631226282951706427248471766745698317888633807) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-1185001500445534626769904989277286927036182860557896631226282951706427248471766745698317888633807 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223093637271250024024707374158525685106247791986890644213213085869626643958495491006712701239706673 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082F04AtanDown ^ 2)) * q11EdgeS004G007082F04AtanH2)) = N3.frac (223093637271250024024707374158525685106247791986890644213213085869626643958495491006712701239706673) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223093637271250024024707374158525685106247791986890644213213085869626643958495491006712701239706673 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223093637271250024024707374158525685106247791986890644213213085869626643958495491006712701239706673 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082F04AtanDown ^ 2)) * q11EdgeS004G007082F04AtanH2)) = q11EdgeS004G007082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F04AtanDown ^ 2) 1 4 q11EdgeS004G007082F04AtanH2 q11EdgeS004G007082F04AtanH1 q11EdgeS004G007082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b6e111730dbd149b : q11EdgeS004G007082F04AtanH0 = N3.frac (811018670416650267355799499740936051623488007587332603125181376327891513606523337872238625550766765810845321576032107430023) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G007082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F04AtanH0_exact : hsum (-q11EdgeS004G007082F04AtanDown ^ 2) 0 6 = q11EdgeS004G007082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G007082F04AtanDown = N3.frac (103504468573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103504468573 : Int) * (103504468573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10713175014579144656329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F04AtanDown ^ 2) = (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) := pow_two q11EdgeS004G007082F04AtanDown
  have hBridge8 : (q11EdgeS004G007082F04AtanDown ^ 2) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F04AtanDown ^ 2)) = N3.frac (-10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F04AtanH0 = N3.frac (811018670416650267355799499740936051623488007587332603125181376327891513606523337872238625550766765810845321576032107430023) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b6e111730dbd149b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F04AtanH1 = N3.frac (223093637271250024024707374158525685106247791986890644213213085869626643958495491006712701239706673) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7f8fece79b329d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-10713175014579144656329 : Int) * (223093637271250024024707374158525685106247791986890644213213085869626643958495491006712701239706673 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-2390041180725938385815039440012688790369317153872803416476320982412487328781638436099660732476651091464177595383352983417 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F04AtanDown ^ 2)) * q11EdgeS004G007082F04AtanH1) = N3.frac (-2390041180725938385815039440012688790369317153872803416476320982412487328781638436099660732476651091464177595383352983417) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-2390041180725938385815039440012688790369317153872803416476320982412487328781638436099660732476651091464177595383352983417 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (811018670416650267355799499740936051623488007587332603125181376327891513606523337872238625550766765810845321576032107430023 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082F04AtanDown ^ 2)) * q11EdgeS004G007082F04AtanH1)) = N3.frac (811018670416650267355799499740936051623488007587332603125181376327891513606523337872238625550766765810845321576032107430023) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (811018670416650267355799499740936051623488007587332603125181376327891513606523337872238625550766765810845321576032107430023 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (811018670416650267355799499740936051623488007587332603125181376327891513606523337872238625550766765810845321576032107430023 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082F04AtanDown ^ 2)) * q11EdgeS004G007082F04AtanH1)) = q11EdgeS004G007082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F04AtanDown ^ 2) 0 5 q11EdgeS004G007082F04AtanH1 q11EdgeS004G007082F04AtanH0 q11EdgeS004G007082F04AtanH1_exact hBridge33
theorem q11EdgeS004G007082F04AtanP0_exact : (q11EdgeS004G007082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G007082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G007082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d5a8828ccf14ad72 : q11EdgeS004G007082F04AtanP1 = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G007082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F04AtanP1_exact : (q11EdgeS004G007082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G007082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G007082F04AtanP1 = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d5a8828ccf14ad72
  have hBridge2 : q11EdgeS004G007082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082F04AtanDown = N3.frac (103504468573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103504468573 : Int) * (103504468573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10713175014579144656329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F04AtanDown ^ 2) = (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) := pow_two q11EdgeS004G007082F04AtanDown
  have hBridge10 : (q11EdgeS004G007082F04AtanDown ^ 2) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10713175014579144656329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10713175014579144656329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F04AtanP0 * (q11EdgeS004G007082F04AtanDown ^ 2)) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10713175014579144656329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10713175014579144656329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F04AtanP0 * (q11EdgeS004G007082F04AtanDown ^ 2)) = q11EdgeS004G007082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F04AtanDown ^ 2) 0 q11EdgeS004G007082F04AtanP0 q11EdgeS004G007082F04AtanP1 q11EdgeS004G007082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5957ed7f3a16cd39 : q11EdgeS004G007082F04AtanP2 = N3.frac (114772118893002856319686328060166435519756241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G007082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F04AtanP2_exact : (q11EdgeS004G007082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G007082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G007082F04AtanP2 = N3.frac (114772118893002856319686328060166435519756241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5957ed7f3a16cd39
  have hBridge2 : q11EdgeS004G007082F04AtanP1 = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d5a8828ccf14ad72
  have hBridge3 : q11EdgeS004G007082F04AtanDown = N3.frac (103504468573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103504468573 : Int) * (103504468573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10713175014579144656329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F04AtanDown ^ 2) = (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) := pow_two q11EdgeS004G007082F04AtanDown
  have hBridge10 : (q11EdgeS004G007082F04AtanDown ^ 2) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10713175014579144656329 : Int) * (10713175014579144656329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (114772118893002856319686328060166435519756241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F04AtanP1 * (q11EdgeS004G007082F04AtanDown ^ 2)) = N3.frac (114772118893002856319686328060166435519756241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114772118893002856319686328060166435519756241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (114772118893002856319686328060166435519756241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F04AtanP1 * (q11EdgeS004G007082F04AtanDown ^ 2)) = q11EdgeS004G007082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F04AtanDown ^ 2) 1 q11EdgeS004G007082F04AtanP1 q11EdgeS004G007082F04AtanP2 q11EdgeS004G007082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_18ed246150d82933 : q11EdgeS004G007082F04AtanP3 = N3.frac (1229573796494825199107134833237662249913179703985392540683797899289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G007082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F04AtanP3_exact : (q11EdgeS004G007082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G007082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G007082F04AtanP3 = N3.frac (1229573796494825199107134833237662249913179703985392540683797899289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_18ed246150d82933
  have hBridge2 : q11EdgeS004G007082F04AtanP2 = N3.frac (114772118893002856319686328060166435519756241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5957ed7f3a16cd39
  have hBridge3 : q11EdgeS004G007082F04AtanDown = N3.frac (103504468573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103504468573 : Int) * (103504468573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10713175014579144656329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F04AtanDown ^ 2) = (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) := pow_two q11EdgeS004G007082F04AtanDown
  have hBridge10 : (q11EdgeS004G007082F04AtanDown ^ 2) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114772118893002856319686328060166435519756241 : Int) * (10713175014579144656329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1229573796494825199107134833237662249913179703985392540683797899289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F04AtanP2 * (q11EdgeS004G007082F04AtanDown ^ 2)) = N3.frac (1229573796494825199107134833237662249913179703985392540683797899289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1229573796494825199107134833237662249913179703985392540683797899289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1229573796494825199107134833237662249913179703985392540683797899289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F04AtanP2 * (q11EdgeS004G007082F04AtanDown ^ 2)) = q11EdgeS004G007082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F04AtanDown ^ 2) 2 q11EdgeS004G007082F04AtanP2 q11EdgeS004G007082F04AtanP3 q11EdgeS004G007082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_52082eff1ef50f0c : q11EdgeS004G007082F04AtanP4 = N3.frac (13172639275189583197174271329334610540188191104133568957587880243899081450088220058450081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G007082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F04AtanP4_exact : (q11EdgeS004G007082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G007082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G007082F04AtanP4 = N3.frac (13172639275189583197174271329334610540188191104133568957587880243899081450088220058450081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_52082eff1ef50f0c
  have hBridge2 : q11EdgeS004G007082F04AtanP3 = N3.frac (1229573796494825199107134833237662249913179703985392540683797899289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_18ed246150d82933
  have hBridge3 : q11EdgeS004G007082F04AtanDown = N3.frac (103504468573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103504468573 : Int) * (103504468573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10713175014579144656329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F04AtanDown ^ 2) = (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) := pow_two q11EdgeS004G007082F04AtanDown
  have hBridge10 : (q11EdgeS004G007082F04AtanDown ^ 2) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1229573796494825199107134833237662249913179703985392540683797899289 : Int) * (10713175014579144656329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13172639275189583197174271329334610540188191104133568957587880243899081450088220058450081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F04AtanP3 * (q11EdgeS004G007082F04AtanDown ^ 2)) = N3.frac (13172639275189583197174271329334610540188191104133568957587880243899081450088220058450081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13172639275189583197174271329334610540188191104133568957587880243899081450088220058450081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13172639275189583197174271329334610540188191104133568957587880243899081450088220058450081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F04AtanP3 * (q11EdgeS004G007082F04AtanDown ^ 2)) = q11EdgeS004G007082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F04AtanDown ^ 2) 3 q11EdgeS004G007082F04AtanP3 q11EdgeS004G007082F04AtanP4 q11EdgeS004G007082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8ca80f237b650522 : q11EdgeS004G007082F04AtanP5 = N3.frac (141120789959024976467017197826132361297513662792203174055064115183418321009304549451291148507958530453147212649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G007082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F04AtanP5_exact : (q11EdgeS004G007082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G007082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G007082F04AtanP5 = N3.frac (141120789959024976467017197826132361297513662792203174055064115183418321009304549451291148507958530453147212649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8ca80f237b650522
  have hBridge2 : q11EdgeS004G007082F04AtanP4 = N3.frac (13172639275189583197174271329334610540188191104133568957587880243899081450088220058450081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_52082eff1ef50f0c
  have hBridge3 : q11EdgeS004G007082F04AtanDown = N3.frac (103504468573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103504468573 : Int) * (103504468573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10713175014579144656329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F04AtanDown ^ 2) = (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) := pow_two q11EdgeS004G007082F04AtanDown
  have hBridge10 : (q11EdgeS004G007082F04AtanDown ^ 2) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13172639275189583197174271329334610540188191104133568957587880243899081450088220058450081 : Int) * (10713175014579144656329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (141120789959024976467017197826132361297513662792203174055064115183418321009304549451291148507958530453147212649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F04AtanP4 * (q11EdgeS004G007082F04AtanDown ^ 2)) = N3.frac (141120789959024976467017197826132361297513662792203174055064115183418321009304549451291148507958530453147212649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141120789959024976467017197826132361297513662792203174055064115183418321009304549451291148507958530453147212649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (141120789959024976467017197826132361297513662792203174055064115183418321009304549451291148507958530453147212649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F04AtanP4 * (q11EdgeS004G007082F04AtanDown ^ 2)) = q11EdgeS004G007082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F04AtanDown ^ 2) 4 q11EdgeS004G007082F04AtanP4 q11EdgeS004G007082F04AtanP5 q11EdgeS004G007082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6e520ce548f679c6 : q11EdgeS004G007082F04AtanP6 = N3.frac (1511851721026697813090083152847134316948092024827966329058178440729878260056674035018475625938088906326776160455683375192049386705521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G007082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F04AtanP6_exact : (q11EdgeS004G007082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G007082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G007082F04AtanP6 = N3.frac (1511851721026697813090083152847134316948092024827966329058178440729878260056674035018475625938088906326776160455683375192049386705521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6e520ce548f679c6
  have hBridge2 : q11EdgeS004G007082F04AtanP5 = N3.frac (141120789959024976467017197826132361297513662792203174055064115183418321009304549451291148507958530453147212649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8ca80f237b650522
  have hBridge3 : q11EdgeS004G007082F04AtanDown = N3.frac (103504468573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103504468573 : Int) * (103504468573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10713175014579144656329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F04AtanDown ^ 2) = (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanDown) := pow_two q11EdgeS004G007082F04AtanDown
  have hBridge10 : (q11EdgeS004G007082F04AtanDown ^ 2) = N3.frac (10713175014579144656329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (141120789959024976467017197826132361297513662792203174055064115183418321009304549451291148507958530453147212649 : Int) * (10713175014579144656329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1511851721026697813090083152847134316948092024827966329058178440729878260056674035018475625938088906326776160455683375192049386705521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F04AtanP5 * (q11EdgeS004G007082F04AtanDown ^ 2)) = N3.frac (1511851721026697813090083152847134316948092024827966329058178440729878260056674035018475625938088906326776160455683375192049386705521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1511851721026697813090083152847134316948092024827966329058178440729878260056674035018475625938088906326776160455683375192049386705521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1511851721026697813090083152847134316948092024827966329058178440729878260056674035018475625938088906326776160455683375192049386705521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F04AtanP5 * (q11EdgeS004G007082F04AtanDown ^ 2)) = q11EdgeS004G007082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F04AtanDown ^ 2) 5 q11EdgeS004G007082F04AtanP5 q11EdgeS004G007082F04AtanP6 q11EdgeS004G007082F04AtanP5_exact hBridge19
def q11EdgeS004G007082F04AtanSeries : QI := ⟨((1319267784731034196724108280394241701567137034313443290320851527945668013532758567561966245047920841337144316820186155977290843801864560792536129188151570534657 : Rat) / (4095 * 2 ^ 520)), ((1319267784743916341585288276180215380937158498806194247790785939259717889058901970483789780983793074023685859961000252498933027180339506800401821795561386471167 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS004G007082F04AtanShifted : QI := ⟨((1319267784731034196724108280394241701567137034313443290320851527945668013532758567561966245047920841337144316820186155977290843801864560792536129188151570534657 : Rat) / (4095 * 2 ^ 520)), ((1319267784743916341585288276180215380937158498806194247790785939259717889058901970483789780983793074023685859961000252498933027180339506800401821795561386471167 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS004G007082F04AtanPositive : QI := ⟨((395952836280196554931285484455010693868157865240178024115022740932592505144666941426945648733194259262890194867574943691175186502829995314739526242882652604396389062934437437 : Rat) / (78105926513671875 * 2 ^ 520)), ((395952836280442262346512580284622678051033473187019201493328753185386140792532603478818579913688677150008462832168558985216290902822847168911674546096857680185673323009630659 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS004G007082F04AtanValue : QI := ⟨((1623908485085 : Rat) / 1099511627776), ((1623908485087 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_aee0d0da9380ae12 : q11EdgeS004G007082F04AtanSeries.lo = N3.frac (1319267784731034196724108280394241701567137034313443290320851527945668013532758567561966245047920841337144316820186155977290843801864560792536129188151570534657) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10de5ec00b0a1d91 : q11EdgeS004G007082F04AtanSeries.hi = N3.frac (1319267784743916341585288276180215380937158498806194247790785939259717889058901970483789780983793074023685859961000252498933027180339506800401821795561386471167) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F04AtanSeries_exact : atser q11EdgeS004G007082F04AtanRatio = q11EdgeS004G007082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G007082F04AtanRatio q11EdgeS004G007082F04AtanDown q11EdgeS004G007082F04AtanUp q11EdgeS004G007082F04AtanH0 q11EdgeS004G007082F04AtanP6 q11EdgeS004G007082F04AtanSeries
    q11EdgeS004G007082F04AtanDown_exact q11EdgeS004G007082F04AtanUp_exact q11EdgeS004G007082F04AtanH0_exact q11EdgeS004G007082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F04AtanDown = N3.frac (103504468573) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G007082F04AtanUp = N3.frac (51752234287) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G007082F04AtanH0 = N3.frac (811018670416650267355799499740936051623488007587332603125181376327891513606523337872238625550766765810845321576032107430023) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b6e111730dbd149b
  have hBridge7 : q11EdgeS004G007082F04AtanP6 = N3.frac (1511851721026697813090083152847134316948092024827966329058178440729878260056674035018475625938088906326776160455683375192049386705521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6e520ce548f679c6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (103504468573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103504468573 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G007082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (103504468573 : Int) * (811018670416650267355799499740936051623488007587332603125181376327891513606523337872238625550766765810845321576032107430023 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (83944056484256422413460397130224837196866020109965452973068617351055133313439796712588183507476053527921490449630494093529775400167179 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanH0) = N3.frac (83944056484256422413460397130224837196866020109965452973068617351055133313439796712588183507476053527921490449630494093529775400167179) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (103504468573 : Int) * (1511851721026697813090083152847134316948092024827966329058178440729878260056674035018475625938088906326776160455683375192049386705521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (156483408946043807088950339711822969381663612256118176637504407107151827550151938856474911899275426848579743968290885266804043585725522350091533 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanP6) = N3.frac (156483408946043807088950339711822969381663612256118176637504407107151827550151938856474911899275426848579743968290885266804043585725522350091533) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (156483408946043807088950339711822969381663612256118176637504407107151827550151938856474911899275426848579743968290885266804043585725522350091533 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (156483408946043807088950339711822969381663612256118176637504407107151827550151938856474911899275426848579743968290885266804043585725522350091533 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanP6) / (13 : Rat)) = N3.frac (156483408946043807088950339711822969381663612256118176637504407107151827550151938856474911899275426848579743968290885266804043585725522350091533) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((83944056484256422413460397130224837196866020109965452973068617351055133313439796712588183507476053527921490449630494093529775400167179 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (156483408946043807088950339711822969381663612256118176637504407107151827550151938856474911899275426848579743968290885266804043585725522350091533 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1319267784731034196724108280394241701567137034313443290320851527945668013532758567561966245047920841337144316820186155977290843801864560792536129188151570534657 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanH0) - ((q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanP6) / (13 : Rat))) = N3.frac (1319267784731034196724108280394241701567137034313443290320851527945668013532758567561966245047920841337144316820186155977290843801864560792536129188151570534657) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((83944056484256422413460397130224837196866020109965452973068617351055133313439796712588183507476053527921490449630494093529775400167179 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (156483408946043807088950339711822969381663612256118176637504407107151827550151938856474911899275426848579743968290885266804043585725522350091533 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1319267784731132781271744287992707740281155482784153738396572882396949641309236073213322840769400420531640860339100761215990867059582647339995136267232128200447 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanH0) + ((q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanP6) / (13 : Rat))) = N3.frac (1319267784731132781271744287992707740281155482784153738396572882396949641309236073213322840769400420531640860339100761215990867059582647339995136267232128200447) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51752234287 : Int) * 1099511627776 - (103504468573 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G007082F04AtanUp - q11EdgeS004G007082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((1319267784731132781271744287992707740281155482784153738396572882396949641309236073213322840769400420531640860339100761215990867059582647339995136267232128200447 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1319267784743916341585288276180215380937158498806194247790785939259717889058901970483789780983793074023685859961000252498933027180339506800401821795561386471167 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanH0) + ((q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G007082F04AtanUp - q11EdgeS004G007082F04AtanDown)) = N3.frac (1319267784743916341585288276180215380937158498806194247790785939259717889058901970483789780983793074023685859961000252498933027180339506800401821795561386471167) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G007082F04AtanSeries.lo = N3.frac (1319267784731034196724108280394241701567137034313443290320851527945668013532758567561966245047920841337144316820186155977290843801864560792536129188151570534657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aee0d0da9380ae12
  have hBridge52 : q11EdgeS004G007082F04AtanSeries.hi = N3.frac (1319267784743916341585288276180215380937158498806194247790785939259717889058901970483789780983793074023685859961000252498933027180339506800401821795561386471167) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10de5ec00b0a1d91
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (1319267784731034196724108280394241701567137034313443290320851527945668013532758567561966245047920841337144316820186155977290843801864560792536129188151570534657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1319267784731034196724108280394241701567137034313443290320851527945668013532758567561966245047920841337144316820186155977290843801864560792536129188151570534657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanH0) - ((q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanP6) / (13 : Rat))) = q11EdgeS004G007082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (1319267784743916341585288276180215380937158498806194247790785939259717889058901970483789780983793074023685859961000252498933027180339506800401821795561386471167 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1319267784743916341585288276180215380937158498806194247790785939259717889058901970483789780983793074023685859961000252498933027180339506800401821795561386471167 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanH0) + ((q11EdgeS004G007082F04AtanDown * q11EdgeS004G007082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G007082F04AtanUp - q11EdgeS004G007082F04AtanDown)) = q11EdgeS004G007082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a29f5f1701fb29f3 : q11EdgeS004G007082F04AtanShifted.lo = N3.frac (1319267784731034196724108280394241701567137034313443290320851527945668013532758567561966245047920841337144316820186155977290843801864560792536129188151570534657) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d36350f575159712 : q11EdgeS004G007082F04AtanShifted.hi = N3.frac (1319267784743916341585288276180215380937158498806194247790785939259717889058901970483789780983793074023685859961000252498933027180339506800401821795561386471167) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F04AtanShifted_exact : atanS q11EdgeS004G007082F04AtanReduced = q11EdgeS004G007082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G007082F04AtanReduced q11EdgeS004G007082F04AtanRatio q11EdgeS004G007082F04AtanIndex q11EdgeS004G007082F04AtanSeries q11EdgeS004G007082F04AtanShifted
    q11EdgeS004G007082F04AtanIndex_exact q11EdgeS004G007082F04AtanRatio_exact q11EdgeS004G007082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F04AtanSeries.lo = N3.frac (1319267784731034196724108280394241701567137034313443290320851527945668013532758567561966245047920841337144316820186155977290843801864560792536129188151570534657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aee0d0da9380ae12
  have hBridge5 : q11EdgeS004G007082F04AtanSeries.hi = N3.frac (1319267784743916341585288276180215380937158498806194247790785939259717889058901970483789780983793074023685859961000252498933027180339506800401821795561386471167) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10de5ec00b0a1d91
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1319267784731034196724108280394241701567137034313443290320851527945668013532758567561966245047920841337144316820186155977290843801864560792536129188151570534657 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1319267784731034196724108280394241701567137034313443290320851527945668013532758567561966245047920841337144316820186155977290843801864560792536129188151570534657 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G007082F04AtanSeries.lo) = N3.frac (1319267784731034196724108280394241701567137034313443290320851527945668013532758567561966245047920841337144316820186155977290843801864560792536129188151570534657) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1319267784743916341585288276180215380937158498806194247790785939259717889058901970483789780983793074023685859961000252498933027180339506800401821795561386471167 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1319267784743916341585288276180215380937158498806194247790785939259717889058901970483789780983793074023685859961000252498933027180339506800401821795561386471167 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G007082F04AtanSeries.hi) = N3.frac (1319267784743916341585288276180215380937158498806194247790785939259717889058901970483789780983793074023685859961000252498933027180339506800401821795561386471167) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G007082F04AtanShifted.lo = N3.frac (1319267784731034196724108280394241701567137034313443290320851527945668013532758567561966245047920841337144316820186155977290843801864560792536129188151570534657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a29f5f1701fb29f3
  have hBridge17 : q11EdgeS004G007082F04AtanShifted.hi = N3.frac (1319267784743916341585288276180215380937158498806194247790785939259717889058901970483789780983793074023685859961000252498933027180339506800401821795561386471167) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d36350f575159712
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (1319267784731034196724108280394241701567137034313443290320851527945668013532758567561966245047920841337144316820186155977290843801864560792536129188151570534657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1319267784731034196724108280394241701567137034313443290320851527945668013532758567561966245047920841337144316820186155977290843801864560792536129188151570534657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G007082F04AtanSeries.lo) = q11EdgeS004G007082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (1319267784743916341585288276180215380937158498806194247790785939259717889058901970483789780983793074023685859961000252498933027180339506800401821795561386471167 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1319267784743916341585288276180215380937158498806194247790785939259717889058901970483789780983793074023685859961000252498933027180339506800401821795561386471167 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G007082F04AtanSeries.hi) = q11EdgeS004G007082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G007082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f71bbe2e4d57bd44 : q11EdgeS004G007082F04AtanPositive.lo = N3.frac (395952836280196554931285484455010693868157865240178024115022740932592505144666941426945648733194259262890194867574943691175186502829995314739526242882652604396389062934437437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_560fbb23f1bd4cfb : q11EdgeS004G007082F04AtanPositive.hi = N3.frac (395952836280442262346512580284622678051033473187019201493328753185386140792532603478818579913688677150008462832168558985216290902822847168911674546096857680185673323009630659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F04AtanPositive_exact : atanP q11EdgeS004G007082F04AtanMagnitude = q11EdgeS004G007082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G007082F04AtanMagnitude q11EdgeS004G007082F04AtanReduced q11EdgeS004G007082F04AtanShifted q11EdgeS004G007082F04AtanPositive
    q11EdgeS004G007082F04AtanReduced_exact q11EdgeS004G007082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F04AtanMagnitude = N3.frac (1459576146841844636341) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (1 : Int) * 137399777870000000000 < (1459576146841844636341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1322176368971844636340 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G007082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G007082F04AtanShifted.lo = N3.frac (1319267784731034196724108280394241701567137034313443290320851527945668013532758567561966245047920841337144316820186155977290843801864560792536129188151570534657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a29f5f1701fb29f3
  have hBridge24 : q11EdgeS004G007082F04AtanShifted.hi = N3.frac (1319267784743916341585288276180215380937158498806194247790785939259717889058901970483789780983793074023685859961000252498933027180339506800401821795561386471167) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d36350f575159712
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1319267784743916341585288276180215380937158498806194247790785939259717889058901970483789780983793074023685859961000252498933027180339506800401821795561386471167 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (395952836280196554931285484455010693868157865240178024115022740932592505144666941426945648733194259262890194867574943691175186502829995314739526242882652604396389062934437437 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082F04AtanShifted.hi) = N3.frac (395952836280196554931285484455010693868157865240178024115022740932592505144666941426945648733194259262890194867574943691175186502829995314739526242882652604396389062934437437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1319267784731034196724108280394241701567137034313443290320851527945668013532758567561966245047920841337144316820186155977290843801864560792536129188151570534657 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (395952836280442262346512580284622678051033473187019201493328753185386140792532603478818579913688677150008462832168558985216290902822847168911674546096857680185673323009630659 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082F04AtanShifted.lo) = N3.frac (395952836280442262346512580284622678051033473187019201493328753185386140792532603478818579913688677150008462832168558985216290902822847168911674546096857680185673323009630659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G007082F04AtanPositive.lo = N3.frac (395952836280196554931285484455010693868157865240178024115022740932592505144666941426945648733194259262890194867574943691175186502829995314739526242882652604396389062934437437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f71bbe2e4d57bd44
  have hBridge46 : q11EdgeS004G007082F04AtanPositive.hi = N3.frac (395952836280442262346512580284622678051033473187019201493328753185386140792532603478818579913688677150008462832168558985216290902822847168911674546096857680185673323009630659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_560fbb23f1bd4cfb
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (395952836280196554931285484455010693868157865240178024115022740932592505144666941426945648733194259262890194867574943691175186502829995314739526242882652604396389062934437437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (395952836280196554931285484455010693868157865240178024115022740932592505144666941426945648733194259262890194867574943691175186502829995314739526242882652604396389062934437437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082F04AtanShifted.hi) = q11EdgeS004G007082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (395952836280442262346512580284622678051033473187019201493328753185386140792532603478818579913688677150008462832168558985216290902822847168911674546096857680185673323009630659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (395952836280442262346512580284622678051033473187019201493328753185386140792532603478818579913688677150008462832168558985216290902822847168911674546096857680185673323009630659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082F04AtanShifted.lo) = q11EdgeS004G007082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G007082F04AtanValue_exact : atanI q11EdgeS004G007082F04AtanArgument = q11EdgeS004G007082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G007082F04AtanArgument q11EdgeS004G007082F04AtanMagnitude q11EdgeS004G007082F04AtanPositive q11EdgeS004G007082F04AtanValue
    q11EdgeS004G007082F04AtanMagnitude_exact q11EdgeS004G007082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F04AtanArgument = N3.frac (1459576146841844636341) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (0 : Int) * 137399777870000000000 ≤ (1459576146841844636341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1459576146841844636341 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G007082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082F04AtanPositive.lo = N3.frac (395952836280196554931285484455010693868157865240178024115022740932592505144666941426945648733194259262890194867574943691175186502829995314739526242882652604396389062934437437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f71bbe2e4d57bd44
  have hBridge10 : q11EdgeS004G007082F04AtanPositive.hi = N3.frac (395952836280442262346512580284622678051033473187019201493328753185386140792532603478818579913688677150008462832168558985216290902822847168911674546096857680185673323009630659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_560fbb23f1bd4cfb
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1623908485085 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (395952836280196554931285484455010693868157865240178024115022740932592505144666941426945648733194259262890194867574943691175186502829995314739526242882652604396389062934437437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 151491425792693325632924436546736708565270108082145060859116411578141786618650588511254513325530556836806434123694644098278863242674023877291638085174488523646613522703450112 rfl
  have hInt13 : (395952836280196554931285484455010693868157865240178024115022740932592505144666941426945648733194259262890194867574943691175186502829995314739526242882652604396389062934437437 : Int) * 1099511627776 < ((1623908485085 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 116599264994000693521155799623443662001272875488781945399565151468931571306892257533685307235960993633851185306352525717376030068433989813775968324395405876353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS004G007082F04AtanPositive.lo) = N3.frac (1623908485085) 1099511627776 := root129_rdn_cert (1623908485085 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1623908485087 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (395952836280442262346512580284622678051033473187019201493328753185386140792532603478818579913688677150008462832168558985216290902822847168911674546096857680185673323009630659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 153558895078976970796658071767281296155671341076809736116965983128902851523826454244157364311016437942229100981511046171520314876804567976151067362561978896898041201645584383 rfl
  have hInt17 : (395952836280442262346512580284622678051033473187019201493328753185386140792532603478818579913688677150008462832168558985216290902822847168911674546096857680185673323009630659 : Int) * 1099511627776 ≤ (1623908485087 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 114531795707717048357422164402899074410871642494117270141715579918170506401716391800782456250475112528428518448536123644134578434303445714916539047007915503101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS004G007082F04AtanPositive.hi) = N3.frac (1623908485087) 1099511627776 := root129_rup_cert (1623908485087 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G007082F04AtanValue.lo = N3.frac (1623908485085) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G007082F04AtanValue.hi = N3.frac (1623908485087) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1623908485085 : Int) * 1099511627776 = (1623908485085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G007082F04AtanPositive.lo) = q11EdgeS004G007082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1623908485087 : Int) * 1099511627776 = (1623908485087 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G007082F04AtanPositive.hi) = q11EdgeS004G007082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G007082F04 : EV := ⟨⟨((1922936552729 : Rat) / 274877906944), ((3845873106331 : Rat) / 549755813888)⟩, ⟨((523867239281 : Rat) / 274877906944), ((4190937914769 : Rat) / 2199023255552)⟩, ⟨((1623908485085 : Rat) / 1099511627776), ((1623908485087 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G007082F04AtU_exact : edge q11EdgeS004G007082F04U q11EdgeS004G007082Y = q11EdgeS004G007082F04 := by
  refine q11Edge082_exact q11EdgeS004G007082F04U q11EdgeS004G007082Y q11EdgeS004G007082F04LogArgument q11EdgeS004G007082F04AtanArgument q11EdgeS004G007082F04LogValue q11EdgeS004G007082F04AtanValue q11EdgeS004G007082F04
    q11EdgeS004G007082F04LogArgument_exact q11EdgeS004G007082F04AtanArgument_exact q11EdgeS004G007082F04LogValue_exact q11EdgeS004G007082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F04U = N3.frac (1459576146841844636341) (217999941800047045000) := rfl
  have hBridge5 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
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
  have hInt17 : 0 < (217999941800047045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217999941800047044999 rfl
  have hInt18 : (0 : Int) * 217999941800047045000 ≤ (1459576146841844636341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1459576146841844636341 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G007082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43599988360009409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43599988360009408 rfl
  have hInt22 : (0 : Int) * 43599988360009409 ≤ (27479955574000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27479955574000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G007082F04LogValue.lo = N3.frac (523867239281) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G007082F04LogValue.hi = N3.frac (4190937914769) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (523867239281 : Int) * (274877906944 : Int) = (523867239281 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F04LogValue.lo) = N3.frac (523867239281) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4190937914769 : Int) * (2199023255552 : Int) = (4190937914769 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F04LogValue.hi) = N3.frac (4190937914769) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G007082F04AtanValue.lo = N3.frac (1623908485085) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G007082F04AtanValue.hi = N3.frac (1623908485087) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((523867239281 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (248989332337 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F04LogValue.lo) - (1 : Rat)) = N3.frac (248989332337) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (59923367715910747490332180480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1459576146841844636341 : Int) * (248989332337 : Int) * (59923367715910747490332180480000 : Int) = (363418890297161967136030156658917 : Int) * 217999941800047045000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F04LogValue.lo) - (1 : Rat))) = N3.frac (363418890297161967136030156658917) (59923367715910747490332180480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27479955574000000 : Int) * (1623908485085 : Int) * (374521048224442171814576128 : Int) = (348632289268573762607734375 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G007082Y * q11EdgeS004G007082F04AtanValue.lo) = N3.frac (348632289268573762607734375) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (59923367715910747490332180480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (59923367715910747490332180480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((363418890297161967136030156658917 : Int) * 374521048224442171814576128 + (348632289268573762607734375 : Int) * 59923367715910747490332180480000) * (59923367715910747490332180480000 : Int) = (419200056580133769153267656658917 : Int) * 59923367715910747490332180480000 * 374521048224442171814576128 := rfl
  have hBridge57 : ((q11EdgeS004G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F04AtanValue.lo)) = N3.frac (419200056580133769153267656658917) (59923367715910747490332180480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4190937914769 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1991914659217 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F04LogValue.hi) - (1 : Rat)) = N3.frac (1991914659217) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1459576146841844636341 : Int) * (1991914659217 : Int) * (479386941727285979922657443840000 : Int) = (2907351123137734909592842308804997 : Int) * 217999941800047045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F04LogValue.hi) - (1 : Rat))) = N3.frac (2907351123137734909592842308804997) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27479955574000000 : Int) * (1623908485087 : Int) * (374521048224442171814576128 : Int) = (348632289269003136913578125 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G007082Y * q11EdgeS004G007082F04AtanValue.hi) = N3.frac (348632289269003136913578125) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2907351123137734909592842308804997 : Int) * 374521048224442171814576128 + (348632289269003136913578125 : Int) * 479386941727285979922657443840000) * (479386941727285979922657443840000 : Int) = (3353600453402058924842222308804997 : Int) * 479386941727285979922657443840000 * 374521048224442171814576128 := rfl
  have hBridge77 : ((q11EdgeS004G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F04AtanValue.hi)) = N3.frac (3353600453402058924842222308804997) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (59923367715910747490332180480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7691746210916 : Int) * 59923367715910747490332180480000 ≤ (419200056580133769153267656658917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31526770731732853238658175598592 rfl
  have hInt80 : (419200056580133769153267656658917 : Int) * 1099511627776 < ((7691746210916 : Int)+1) * 59923367715910747490332180480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28396596984177894251674004881407 rfl
  have hBridge81 : (rdn ((q11EdgeS004G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F04AtanValue.lo))) = N3.frac (7691746210916) 1099511627776 := root129_rdn_cert (7691746210916 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (479386941727285979922657443840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7691746212662 : Int)-1) * 479386941727285979922657443840000 < (3353600453402058924842222308804997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438003850595815368643884374556671 rfl
  have hInt84 : (3353600453402058924842222308804997 : Int) * 1099511627776 ≤ (7691746212662 : Int) * 479386941727285979922657443840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41383091131470611278773069283328 rfl
  have hBridge85 : (rup ((q11EdgeS004G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F04AtanValue.hi))) = N3.frac (7691746212662) 1099511627776 := root129_rup_cert (7691746212662 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G007082F04.g.lo = N3.frac (1922936552729) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7691746210916 : Int) * 274877906944 = (1922936552729 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F04AtanValue.lo))) = q11EdgeS004G007082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G007082F04.g.hi = N3.frac (3845873106331) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7691746212662 : Int) * 549755813888 = (3845873106331 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F04AtanValue.hi))) = q11EdgeS004G007082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G007082F04.l.lo = N3.frac (523867239281) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (523867239281 : Int) * 274877906944 = (523867239281 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F04LogValue.lo) = q11EdgeS004G007082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G007082F04.l.hi = N3.frac (4190937914769) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4190937914769 : Int) * 2199023255552 = (4190937914769 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F04LogValue.hi) = q11EdgeS004G007082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G007082F04.a.lo = N3.frac (1623908485085) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1623908485085 : Int) * 1099511627776 = (1623908485085 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G007082F04AtanValue.lo = q11EdgeS004G007082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G007082F04.a.hi = N3.frac (1623908485087) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1623908485087 : Int) * 1099511627776 = (1623908485087 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G007082F04AtanValue.hi = q11EdgeS004G007082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G007082F04_exact : edge (q11EdgeS004G007082X + frequencyEdge 4) q11EdgeS004G007082Y = q11EdgeS004G007082F04 := by
  rw [q11EdgeS004G007082F04U_exact]
  exact q11EdgeS004G007082F04AtU_exact

end Li2Lean.P0.Q11Data
end
