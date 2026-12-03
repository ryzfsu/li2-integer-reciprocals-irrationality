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
def q11EdgeS004G007082F03U : Rat := ((1241576205041797591341 : Rat) / 217999941800047045000)
def q11EdgeS004G007082F03LogArgument : Rat := ((1560390171884717156409246320451909238178281 : Rat) / 47523974624823898854523964213232025000000)
def q11EdgeS004G007082F03AtanArgument : Rat := ((1241576205041797591341 : Rat) / 137399777870000000000)
theorem q11EdgeS004G007082F03U_exact : q11EdgeS004G007082X + frequencyEdge 3 = q11EdgeS004G007082F03U := by
  have hBridge1 : q11EdgeS004G007082X = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478576408741632933841 : Int) * 2 + (7 : Int) * 217999941800047045000) * (217999941800047045000 : Int) = (1241576205041797591341 : Int) * 217999941800047045000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G007082X + frequencyEdge 3) = N3.frac (1241576205041797591341) (217999941800047045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G007082F03U = N3.frac (1241576205041797591341) (217999941800047045000) := rfl
  have hInt9 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1241576205041797591341 : Int) * 217999941800047045000 = (1241576205041797591341 : Int) * 217999941800047045000 := rfl
  have hBridge12 : (q11EdgeS004G007082X + frequencyEdge 3) = q11EdgeS004G007082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G007082F03LogArgument_exact : q11EdgeS004G007082F03U ^ 2 + q11EdgeS004G007082Y ^ 2 = q11EdgeS004G007082F03LogArgument := by
  have hBridge1 : q11EdgeS004G007082F03U = N3.frac (1241576205041797591341) (217999941800047045000) := rfl
  have hInt2 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1241576205041797591341 : Int) * (1241576205041797591341 : Int) * (47523974624823898854523964213232025000000 : Int) = (1541511472925991814672346320451909238178281 : Int) * 217999941800047045000 * 217999941800047045000 := rfl
  have hBridge6 : (q11EdgeS004G007082F03U * q11EdgeS004G007082F03U) = N3.frac (1541511472925991814672346320451909238178281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F03U ^ 2) = (q11EdgeS004G007082F03U * q11EdgeS004G007082F03U) := pow_two q11EdgeS004G007082F03U
  have hBridge8 : (q11EdgeS004G007082F03U ^ 2) = N3.frac (1541511472925991814672346320451909238178281) (47523974624823898854523964213232025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1541511472925991814672346320451909238178281 : Int) * 1900958984992955954180958568529281 + (755147958349013669476000000000000 : Int) * 47523974624823898854523964213232025000000) * (47523974624823898854523964213232025000000 : Int) = (1560390171884717156409246320451909238178281 : Int) * 47523974624823898854523964213232025000000 * 1900958984992955954180958568529281 := rfl
  have hBridge21 : ((q11EdgeS004G007082F03U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = N3.frac (1560390171884717156409246320451909238178281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G007082F03LogArgument = N3.frac (1560390171884717156409246320451909238178281) (47523974624823898854523964213232025000000) := rfl
  have hInt23 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1560390171884717156409246320451909238178281 : Int) * 47523974624823898854523964213232025000000 = (1560390171884717156409246320451909238178281 : Int) * 47523974624823898854523964213232025000000 := rfl
  have hBridge26 : ((q11EdgeS004G007082F03U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = q11EdgeS004G007082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G007082F03AtanArgument_exact : q11EdgeS004G007082F03U / q11EdgeS004G007082Y = q11EdgeS004G007082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G007082F03U = N3.frac (1241576205041797591341) (217999941800047045000) := rfl
  have hBridge2 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27479955574000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1241576205041797591341 : Int) * 43599988360009409 * (137399777870000000000 : Int) = (1241576205041797591341 : Int) * 217999941800047045000 * (27479955574000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G007082F03U / q11EdgeS004G007082Y) = N3.frac (1241576205041797591341) (137399777870000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G007082F03AtanArgument = N3.frac (1241576205041797591341) (137399777870000000000) := rfl
  have hInt10 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1241576205041797591341 : Int) * 137399777870000000000 = (1241576205041797591341 : Int) * 137399777870000000000 := rfl
  have hBridge13 : (q11EdgeS004G007082F03U / q11EdgeS004G007082Y) = q11EdgeS004G007082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G007082F03LogK : Int := 5
def q11EdgeS004G007082F03LogDown : Rat := ((282039741421 : Rat) / 274877906944)
def q11EdgeS004G007082F03LogUp : Rat := ((1128158965685 : Rat) / 1099511627776)
def q11EdgeS004G007082F03LogY : Rat := ((7161834477 : Rat) / 556917648365)
theorem q11EdgeS004G007082F03LogK_exact : logRed q11EdgeS004G007082F03LogArgument = q11EdgeS004G007082F03LogK := by
  have hBridge1 : q11EdgeS004G007082F03LogArgument = N3.frac (1560390171884717156409246320451909238178281) (47523974624823898854523964213232025000000) := rfl
  have hInt2 : (47523974624823898854523964213232025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3965101504520903621113519923750004211879 : Int) * 1560390171884717156409246320451909238178281 + (130189140681594450270165556728801725573244 : Int) * 47523974624823898854523964213232025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G007082F03LogArgument.num = (1560390171884717156409246320451909238178281 : Int) ∧ q11EdgeS004G007082F03LogArgument.den = (47523974624823898854523964213232025000000 : Nat) := N3.canonical hInt2 (-3965101504520903621113519923750004211879) (130189140681594450270165556728801725573244) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1560390171884717156409246320451909238178281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1560390171884717156409246320451909238178281 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1560390171884717156409246320451909238178281 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1560390171884717156409246320451909238178281 : Int) * 1 * (1520767187994364763344766854823424800000000 : Int) = (1560390171884717156409246320451909238178281 : Int) * 47523974624823898854523964213232025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G007082F03LogArgument / pow2z (5 : Int)) = N3.frac (1560390171884717156409246320451909238178281) (1520767187994364763344766854823424800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1520767187994364763344766854823424800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1520767187994364763344766854823424799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1560390171884717156409246320451909238178281 : Int) * 3 ≤ (4 : Int) * 1520767187994364763344766854823424800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1401898236323307584151328457937971485465157 rfl
  have hBridge42 : (q11EdgeS004G007082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1520767187994364763344766854823424800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1520767187994364763344766854823424799999999 rfl
  have hInt45 : (2 : Int) * 1520767187994364763344766854823424800000000 ≤ (1560390171884717156409246320451909238178281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1639636139665421942538205251708878114534843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G007082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 135 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G007082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G007082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1560390171884717156409246320451909238178281 : Int) - (Nat.log2 47523974624823898854523964213232025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G007082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G007082F03LogDown_exact : rdn (q11EdgeS004G007082F03LogArgument / pow2z q11EdgeS004G007082F03LogK) = q11EdgeS004G007082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G007082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G007082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F03LogArgument = N3.frac (1560390171884717156409246320451909238178281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1520767187994364763344766854823424800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1560390171884717156409246320451909238178281 : Int) * 1 * (1520767187994364763344766854823424800000000 : Int) = (1560390171884717156409246320451909238178281 : Int) * 47523974624823898854523964213232025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F03LogArgument / pow2z q11EdgeS004G007082F03LogK) = N3.frac (1560390171884717156409246320451909238178281) (1520767187994364763344766854823424800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1520767187994364763344766854823424800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1128158965684 : Int) * 1520767187994364763344766854823424800000000 ≤ (1560390171884717156409246320451909238178281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 750056625236801785696537573859263999533056 rfl
  have hInt18 : (1560390171884717156409246320451909238178281 : Int) * 1099511627776 < ((1128158965684 : Int)+1) * 1520767187994364763344766854823424800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 770710562757562977648229280964160800466943 rfl
  have hBridge19 : (rdn (q11EdgeS004G007082F03LogArgument / pow2z q11EdgeS004G007082F03LogK)) = N3.frac (1128158965684) 1099511627776 := root129_rdn_cert (1128158965684 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082F03LogDown = N3.frac (282039741421) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128158965684 : Int) * 274877906944 = (282039741421 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G007082F03LogArgument / pow2z q11EdgeS004G007082F03LogK)) = q11EdgeS004G007082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082F03LogUp_exact : rup (q11EdgeS004G007082F03LogArgument / pow2z q11EdgeS004G007082F03LogK) = q11EdgeS004G007082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G007082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G007082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F03LogArgument = N3.frac (1560390171884717156409246320451909238178281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1520767187994364763344766854823424800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1560390171884717156409246320451909238178281 : Int) * 1 * (1520767187994364763344766854823424800000000 : Int) = (1560390171884717156409246320451909238178281 : Int) * 47523974624823898854523964213232025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F03LogArgument / pow2z q11EdgeS004G007082F03LogK) = N3.frac (1560390171884717156409246320451909238178281) (1520767187994364763344766854823424800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1520767187994364763344766854823424800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1128158965685 : Int)-1) * 1520767187994364763344766854823424800000000 < (1560390171884717156409246320451909238178281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750056625236801785696537573859263999533055 rfl
  have hInt18 : (1560390171884717156409246320451909238178281 : Int) * 1099511627776 ≤ (1128158965685 : Int) * 1520767187994364763344766854823424800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 770710562757562977648229280964160800466944 rfl
  have hBridge19 : (rup (q11EdgeS004G007082F03LogArgument / pow2z q11EdgeS004G007082F03LogK)) = N3.frac (1128158965685) 1099511627776 := root129_rup_cert (1128158965685 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082F03LogUp = N3.frac (1128158965685) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128158965685 : Int) * 1099511627776 = (1128158965685 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G007082F03LogArgument / pow2z q11EdgeS004G007082F03LogK)) = q11EdgeS004G007082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082F03LogY_exact : logCoordinate q11EdgeS004G007082F03LogDown = q11EdgeS004G007082F03LogY := by
  have hBridge1 : q11EdgeS004G007082F03LogDown = N3.frac (282039741421) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((282039741421 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (7161834477 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G007082F03LogDown - (1 : Rat)) = N3.frac (7161834477) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((282039741421 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (556917648365 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G007082F03LogDown + (1 : Rat)) = N3.frac (556917648365) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7161834477 : Int) * 274877906944 * (556917648365 : Int) = (7161834477 : Int) * 274877906944 * (556917648365 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G007082F03LogDown - (1 : Rat)) / (q11EdgeS004G007082F03LogDown + (1 : Rat))) = N3.frac (7161834477) (556917648365) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G007082F03LogDown = ((q11EdgeS004G007082F03LogDown - (1 : Rat)) / (q11EdgeS004G007082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G007082F03LogDown = N3.frac (7161834477) (556917648365) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G007082F03LogY = N3.frac (7161834477) (556917648365) := rfl
  have hInt23 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7161834477 : Int) * 556917648365 = (7161834477 : Int) * 556917648365 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G007082F03LogDown = q11EdgeS004G007082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G007082F03LogH0 : Rat := ((31573769447010111091514429793307848694636325650862722348369163775033721297093708198356016267595280505986796061109077924 : Rat) / 31572028879270637044658760945278088015013871873773698229184124228655292253835932891735626326717789359187930294326171875)
def q11EdgeS004G007082F03LogH1 : Rat := ((101803714804693709190616586811845582593272143733612796974062716059656830757031344320837540861643 : Rat) / 305380839647927264753662629000012197106991038148835290538328823310964468346364032397602137890625)
def q11EdgeS004G007082F03LogH2 : Rat := ((65647753481968100146280224896411186822747192536756697593842909275045664 : Rat) / 328199994089294992158453098335317696717202482945638323180689155843421875)
def q11EdgeS004G007082F03LogH3 : Rat := ((1058308958289314457467329694662385582604730738087 : Rat) / 7407209833899059450941645666531956746484081348125)
def q11EdgeS004G007082F03LogH4 : Rat := ((3412191564522103171677236 : Rat) / 30705569438979776930149275)
def q11EdgeS004G007082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082F03LogP1 : Rat := ((51291873075945863529 : Rat) / 310157267060401787173225)
def q11EdgeS004G007082F03LogP2 : Rat := ((2630856243638940179777373821165492333841 : Rat) / 96197530310377395466774619045869568136156900625)
def q11EdgeS004G007082F03LogP3 : Rat := ((134941544529788226799558751552312302594097906702984294384889 : Rat) / 29836363099026817468950281666847063337927498449603483925517195985765625)
def q11EdgeS004G007082F03LogP4 : Rat := ((6921404574693994571149937088449944863803567417374431451913759265482140993813281 : Rat) / 9253964837815977719807958454545824154757304186328342137525115857908014192314061587806125390625)
def q11EdgeS004G007082F03LogP5 : Rat := ((355011804952475430664818435735184341527569991692907554422035701738690946676430555068192872133728649 : Rat) / 2870184443570057913150796449570735274092170170343063475380374929877753841257812081066875120610708123562539117666015625)
def q11EdgeS004G007082F03LogP6 : Rat := ((18209220440084818915384838161783539539128312797834227262260864420395879097789618779273266193043144036688280014871542321 : Rat) / 890208562976969155282994243557384763825797914568521518782930488411283096520656308249444518197425224072392181082266908697848326577617431640625)
theorem q11EdgeS004G007082F03LogH6_exact : hsum (q11EdgeS004G007082F03LogY ^ 2) 6 0 = q11EdgeS004G007082F03LogH6 := by
  have hBridge1 : q11EdgeS004G007082F03LogY = N3.frac (7161834477) (556917648365) := rfl
  have hInt2 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7161834477 : Int) * (7161834477 : Int) * (310157267060401787173225 : Int) = (51291873075945863529 : Int) * 556917648365 * 556917648365 := rfl
  have hBridge6 : (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) = N3.frac (51291873075945863529) (310157267060401787173225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F03LogY ^ 2) = (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) := pow_two q11EdgeS004G007082F03LogY
  have hBridge8 : (q11EdgeS004G007082F03LogY ^ 2) = N3.frac (51291873075945863529) (310157267060401787173225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G007082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G007082F03LogH5_exact : hsum (q11EdgeS004G007082F03LogY ^ 2) 5 1 = q11EdgeS004G007082F03LogH5 := by
  have hBridge1 : q11EdgeS004G007082F03LogY = N3.frac (7161834477) (556917648365) := rfl
  have hInt2 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7161834477 : Int) * (7161834477 : Int) * (310157267060401787173225 : Int) = (51291873075945863529 : Int) * 556917648365 * 556917648365 := rfl
  have hBridge6 : (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) = N3.frac (51291873075945863529) (310157267060401787173225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F03LogY ^ 2) = (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) := pow_two q11EdgeS004G007082F03LogY
  have hBridge8 : (q11EdgeS004G007082F03LogY ^ 2) = N3.frac (51291873075945863529) (310157267060401787173225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51291873075945863529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 310157267060401787173225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G007082F03LogY ^ 2) * q11EdgeS004G007082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082F03LogY ^ 2) * q11EdgeS004G007082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082F03LogY ^ 2) * q11EdgeS004G007082F03LogH6)) = q11EdgeS004G007082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F03LogY ^ 2) 5 0 q11EdgeS004G007082F03LogH6 q11EdgeS004G007082F03LogH5 q11EdgeS004G007082F03LogH6_exact hBridge32
theorem q11EdgeS004G007082F03LogH4_exact : hsum (q11EdgeS004G007082F03LogY ^ 2) 4 2 = q11EdgeS004G007082F03LogH4 := by
  have hBridge1 : q11EdgeS004G007082F03LogY = N3.frac (7161834477) (556917648365) := rfl
  have hInt2 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7161834477 : Int) * (7161834477 : Int) * (310157267060401787173225 : Int) = (51291873075945863529 : Int) * 556917648365 * 556917648365 := rfl
  have hBridge6 : (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) = N3.frac (51291873075945863529) (310157267060401787173225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F03LogY ^ 2) = (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) := pow_two q11EdgeS004G007082F03LogY
  have hBridge8 : (q11EdgeS004G007082F03LogY ^ 2) = N3.frac (51291873075945863529) (310157267060401787173225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F03LogH4 = N3.frac (3412191564522103171677236) (30705569438979776930149275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3411729937664419658905475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51291873075945863529 : Int) * (1 : Int) * (3411729937664419658905475 : Int) = (51291873075945863529 : Int) * 310157267060401787173225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G007082F03LogY ^ 2) * q11EdgeS004G007082F03LogH5) = N3.frac (51291873075945863529) (3411729937664419658905475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3411729937664419658905475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30705569438979776930149275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3411729937664419658905475 + (51291873075945863529 : Int) * 9) * (30705569438979776930149275 : Int) = (3412191564522103171677236 : Int) * 9 * 3411729937664419658905475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082F03LogY ^ 2) * q11EdgeS004G007082F03LogH5)) = N3.frac (3412191564522103171677236) (30705569438979776930149275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30705569438979776930149275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30705569438979776930149275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3412191564522103171677236 : Int) * 30705569438979776930149275 = (3412191564522103171677236 : Int) * 30705569438979776930149275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082F03LogY ^ 2) * q11EdgeS004G007082F03LogH5)) = q11EdgeS004G007082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F03LogY ^ 2) 4 1 q11EdgeS004G007082F03LogH5 q11EdgeS004G007082F03LogH4 q11EdgeS004G007082F03LogH5_exact hBridge32
theorem q11EdgeS004G007082F03LogH3_exact : hsum (q11EdgeS004G007082F03LogY ^ 2) 3 3 = q11EdgeS004G007082F03LogH3 := by
  have hBridge1 : q11EdgeS004G007082F03LogY = N3.frac (7161834477) (556917648365) := rfl
  have hInt2 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7161834477 : Int) * (7161834477 : Int) * (310157267060401787173225 : Int) = (51291873075945863529 : Int) * 556917648365 * 556917648365 := rfl
  have hBridge6 : (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) = N3.frac (51291873075945863529) (310157267060401787173225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F03LogY ^ 2) = (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) := pow_two q11EdgeS004G007082F03LogY
  have hBridge8 : (q11EdgeS004G007082F03LogY ^ 2) = N3.frac (51291873075945863529) (310157267060401787173225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F03LogH3 = N3.frac (1058308958289314457467329694662385582604730738087) (7407209833899059450941645666531956746484081348125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F03LogH4 = N3.frac (3412191564522103171677236) (30705569438979776930149275) := rfl
  have hInt19 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30705569438979776930149275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1058172833414151350134520809504565249497725906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51291873075945863529 : Int) * (3412191564522103171677236 : Int) * (1058172833414151350134520809504565249497725906875 : Int) = (19446410737586761829840736831476158143547316 : Int) * 310157267060401787173225 * 30705569438979776930149275 := rfl
  have hBridge23 : ((q11EdgeS004G007082F03LogY ^ 2) * q11EdgeS004G007082F03LogH4) = N3.frac (19446410737586761829840736831476158143547316) (1058172833414151350134520809504565249497725906875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1058172833414151350134520809504565249497725906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7407209833899059450941645666531956746484081348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1058172833414151350134520809504565249497725906875 + (19446410737586761829840736831476158143547316 : Int) * 7) * (7407209833899059450941645666531956746484081348125 : Int) = (1058308958289314457467329694662385582604730738087 : Int) * 7 * 1058172833414151350134520809504565249497725906875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082F03LogY ^ 2) * q11EdgeS004G007082F03LogH4)) = N3.frac (1058308958289314457467329694662385582604730738087) (7407209833899059450941645666531956746484081348125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7407209833899059450941645666531956746484081348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7407209833899059450941645666531956746484081348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1058308958289314457467329694662385582604730738087 : Int) * 7407209833899059450941645666531956746484081348125 = (1058308958289314457467329694662385582604730738087 : Int) * 7407209833899059450941645666531956746484081348125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082F03LogY ^ 2) * q11EdgeS004G007082F03LogH4)) = q11EdgeS004G007082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F03LogY ^ 2) 3 2 q11EdgeS004G007082F03LogH4 q11EdgeS004G007082F03LogH3 q11EdgeS004G007082F03LogH4_exact hBridge32
theorem q11EdgeS004G007082F03LogH2_exact : hsum (q11EdgeS004G007082F03LogY ^ 2) 2 4 = q11EdgeS004G007082F03LogH2 := by
  have hBridge1 : q11EdgeS004G007082F03LogY = N3.frac (7161834477) (556917648365) := rfl
  have hInt2 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7161834477 : Int) * (7161834477 : Int) * (310157267060401787173225 : Int) = (51291873075945863529 : Int) * 556917648365 * 556917648365 := rfl
  have hBridge6 : (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) = N3.frac (51291873075945863529) (310157267060401787173225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F03LogY ^ 2) = (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) := pow_two q11EdgeS004G007082F03LogY
  have hBridge8 : (q11EdgeS004G007082F03LogY ^ 2) = N3.frac (51291873075945863529) (310157267060401787173225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F03LogH2 = N3.frac (65647753481968100146280224896411186822747192536756697593842909275045664) (328199994089294992158453098335317696717202482945638323180689155843421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F03LogH3 = N3.frac (1058308958289314457467329694662385582604730738087) (7407209833899059450941645666531956746484081348125) := rfl
  have hInt19 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7407209833899059450941645666531956746484081348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (328199994089294992158453098335317696717202482945638323180689155843421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51291873075945863529 : Int) * (1058308958289314457467329694662385582604730738087 : Int) * (328199994089294992158453098335317696717202482945638323180689155843421875 : Int) = (7754664109101714589605229347647479306695947629032957705078106361289 : Int) * 310157267060401787173225 * 7407209833899059450941645666531956746484081348125 := rfl
  have hBridge23 : ((q11EdgeS004G007082F03LogY ^ 2) * q11EdgeS004G007082F03LogH3) = N3.frac (7754664109101714589605229347647479306695947629032957705078106361289) (328199994089294992158453098335317696717202482945638323180689155843421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (328199994089294992158453098335317696717202482945638323180689155843421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (328199994089294992158453098335317696717202482945638323180689155843421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 328199994089294992158453098335317696717202482945638323180689155843421875 + (7754664109101714589605229347647479306695947629032957705078106361289 : Int) * 5) * (328199994089294992158453098335317696717202482945638323180689155843421875 : Int) = (65647753481968100146280224896411186822747192536756697593842909275045664 : Int) * 5 * 328199994089294992158453098335317696717202482945638323180689155843421875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082F03LogY ^ 2) * q11EdgeS004G007082F03LogH3)) = N3.frac (65647753481968100146280224896411186822747192536756697593842909275045664) (328199994089294992158453098335317696717202482945638323180689155843421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (328199994089294992158453098335317696717202482945638323180689155843421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (328199994089294992158453098335317696717202482945638323180689155843421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65647753481968100146280224896411186822747192536756697593842909275045664 : Int) * 328199994089294992158453098335317696717202482945638323180689155843421875 = (65647753481968100146280224896411186822747192536756697593842909275045664 : Int) * 328199994089294992158453098335317696717202482945638323180689155843421875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082F03LogY ^ 2) * q11EdgeS004G007082F03LogH3)) = q11EdgeS004G007082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F03LogY ^ 2) 2 3 q11EdgeS004G007082F03LogH3 q11EdgeS004G007082F03LogH2 q11EdgeS004G007082F03LogH3_exact hBridge32
theorem q11EdgeS004G007082F03LogH1_exact : hsum (q11EdgeS004G007082F03LogY ^ 2) 1 5 = q11EdgeS004G007082F03LogH1 := by
  have hBridge1 : q11EdgeS004G007082F03LogY = N3.frac (7161834477) (556917648365) := rfl
  have hInt2 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7161834477 : Int) * (7161834477 : Int) * (310157267060401787173225 : Int) = (51291873075945863529 : Int) * 556917648365 * 556917648365 := rfl
  have hBridge6 : (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) = N3.frac (51291873075945863529) (310157267060401787173225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F03LogY ^ 2) = (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) := pow_two q11EdgeS004G007082F03LogY
  have hBridge8 : (q11EdgeS004G007082F03LogY ^ 2) = N3.frac (51291873075945863529) (310157267060401787173225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F03LogH1 = N3.frac (101803714804693709190616586811845582593272143733612796974062716059656830757031344320837540861643) (305380839647927264753662629000012197106991038148835290538328823310964468346364032397602137890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F03LogH2 = N3.frac (65647753481968100146280224896411186822747192536756697593842909275045664) (328199994089294992158453098335317696717202482945638323180689155843421875) := rfl
  have hInt19 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (328199994089294992158453098335317696717202482945638323180689155843421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101793613215975754917887543000004065702330346049611763512776274436988156115454677465867379296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51291873075945863529 : Int) * (65647753481968100146280224896411186822747192536756697593842909275045664 : Int) * (101793613215975754917887543000004065702330346049611763512776274436988156115454677465867379296875 : Int) = (3367196239318090909681270613838963647265894667011153762147207556224880525555618323387188256 : Int) * 310157267060401787173225 * 328199994089294992158453098335317696717202482945638323180689155843421875 := rfl
  have hBridge23 : ((q11EdgeS004G007082F03LogY ^ 2) * q11EdgeS004G007082F03LogH2) = N3.frac (3367196239318090909681270613838963647265894667011153762147207556224880525555618323387188256) (101793613215975754917887543000004065702330346049611763512776274436988156115454677465867379296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101793613215975754917887543000004065702330346049611763512776274436988156115454677465867379296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (305380839647927264753662629000012197106991038148835290538328823310964468346364032397602137890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101793613215975754917887543000004065702330346049611763512776274436988156115454677465867379296875 + (3367196239318090909681270613838963647265894667011153762147207556224880525555618323387188256 : Int) * 3) * (305380839647927264753662629000012197106991038148835290538328823310964468346364032397602137890625 : Int) = (101803714804693709190616586811845582593272143733612796974062716059656830757031344320837540861643 : Int) * 3 * 101793613215975754917887543000004065702330346049611763512776274436988156115454677465867379296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082F03LogY ^ 2) * q11EdgeS004G007082F03LogH2)) = N3.frac (101803714804693709190616586811845582593272143733612796974062716059656830757031344320837540861643) (305380839647927264753662629000012197106991038148835290538328823310964468346364032397602137890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (305380839647927264753662629000012197106991038148835290538328823310964468346364032397602137890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305380839647927264753662629000012197106991038148835290538328823310964468346364032397602137890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101803714804693709190616586811845582593272143733612796974062716059656830757031344320837540861643 : Int) * 305380839647927264753662629000012197106991038148835290538328823310964468346364032397602137890625 = (101803714804693709190616586811845582593272143733612796974062716059656830757031344320837540861643 : Int) * 305380839647927264753662629000012197106991038148835290538328823310964468346364032397602137890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082F03LogY ^ 2) * q11EdgeS004G007082F03LogH2)) = q11EdgeS004G007082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F03LogY ^ 2) 1 4 q11EdgeS004G007082F03LogH2 q11EdgeS004G007082F03LogH1 q11EdgeS004G007082F03LogH2_exact hBridge32
theorem q11EdgeS004G007082F03LogH0_exact : hsum (q11EdgeS004G007082F03LogY ^ 2) 0 6 = q11EdgeS004G007082F03LogH0 := by
  have hBridge1 : q11EdgeS004G007082F03LogY = N3.frac (7161834477) (556917648365) := rfl
  have hInt2 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7161834477 : Int) * (7161834477 : Int) * (310157267060401787173225 : Int) = (51291873075945863529 : Int) * 556917648365 * 556917648365 := rfl
  have hBridge6 : (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) = N3.frac (51291873075945863529) (310157267060401787173225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F03LogY ^ 2) = (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) := pow_two q11EdgeS004G007082F03LogY
  have hBridge8 : (q11EdgeS004G007082F03LogY ^ 2) = N3.frac (51291873075945863529) (310157267060401787173225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F03LogH0 = N3.frac (31573769447010111091514429793307848694636325650862722348369163775033721297093708198356016267595280505986796061109077924) (31572028879270637044658760945278088015013871873773698229184124228655292253835932891735626326717789359187930294326171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F03LogH1 = N3.frac (101803714804693709190616586811845582593272143733612796974062716059656830757031344320837540861643) (305380839647927264753662629000012197106991038148835290538328823310964468346364032397602137890625) := rfl
  have hInt19 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (305380839647927264753662629000012197106991038148835290538328823310964468346364032397602137890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31572028879270637044658760945278088015013871873773698229184124228655292253835932891735626326717789359187930294326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51291873075945863529 : Int) * (101803714804693709190616586811845582593272143733612796974062716059656830757031344320837540861643 : Int) * (31572028879270637044658760945278088015013871873773698229184124228655292253835932891735626326717789359187930294326171875 : Int) = (1740567739474046855668848029760679622453777089024119185039546378429043257775306620389940877491146798865766782906049 : Int) * 310157267060401787173225 * 305380839647927264753662629000012197106991038148835290538328823310964468346364032397602137890625 := rfl
  have hBridge23 : ((q11EdgeS004G007082F03LogY ^ 2) * q11EdgeS004G007082F03LogH1) = N3.frac (1740567739474046855668848029760679622453777089024119185039546378429043257775306620389940877491146798865766782906049) (31572028879270637044658760945278088015013871873773698229184124228655292253835932891735626326717789359187930294326171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31572028879270637044658760945278088015013871873773698229184124228655292253835932891735626326717789359187930294326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31572028879270637044658760945278088015013871873773698229184124228655292253835932891735626326717789359187930294326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31572028879270637044658760945278088015013871873773698229184124228655292253835932891735626326717789359187930294326171875 + (1740567739474046855668848029760679622453777089024119185039546378429043257775306620389940877491146798865766782906049 : Int) * 1) * (31572028879270637044658760945278088015013871873773698229184124228655292253835932891735626326717789359187930294326171875 : Int) = (31573769447010111091514429793307848694636325650862722348369163775033721297093708198356016267595280505986796061109077924 : Int) * 1 * 31572028879270637044658760945278088015013871873773698229184124228655292253835932891735626326717789359187930294326171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082F03LogY ^ 2) * q11EdgeS004G007082F03LogH1)) = N3.frac (31573769447010111091514429793307848694636325650862722348369163775033721297093708198356016267595280505986796061109077924) (31572028879270637044658760945278088015013871873773698229184124228655292253835932891735626326717789359187930294326171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31572028879270637044658760945278088015013871873773698229184124228655292253835932891735626326717789359187930294326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31572028879270637044658760945278088015013871873773698229184124228655292253835932891735626326717789359187930294326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31573769447010111091514429793307848694636325650862722348369163775033721297093708198356016267595280505986796061109077924 : Int) * 31572028879270637044658760945278088015013871873773698229184124228655292253835932891735626326717789359187930294326171875 = (31573769447010111091514429793307848694636325650862722348369163775033721297093708198356016267595280505986796061109077924 : Int) * 31572028879270637044658760945278088015013871873773698229184124228655292253835932891735626326717789359187930294326171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082F03LogY ^ 2) * q11EdgeS004G007082F03LogH1)) = q11EdgeS004G007082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F03LogY ^ 2) 0 5 q11EdgeS004G007082F03LogH1 q11EdgeS004G007082F03LogH0 q11EdgeS004G007082F03LogH1_exact hBridge32
theorem q11EdgeS004G007082F03LogP0_exact : (q11EdgeS004G007082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G007082F03LogP0 := by
  have hBridge1 : q11EdgeS004G007082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G007082F03LogP1_exact : (q11EdgeS004G007082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G007082F03LogP1 := by
  have hBridge1 : q11EdgeS004G007082F03LogP1 = N3.frac (51291873075945863529) (310157267060401787173225) := rfl
  have hBridge2 : q11EdgeS004G007082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082F03LogY = N3.frac (7161834477) (556917648365) := rfl
  have hInt4 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7161834477 : Int) * (7161834477 : Int) * (310157267060401787173225 : Int) = (51291873075945863529 : Int) * 556917648365 * 556917648365 := rfl
  have hBridge8 : (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) = N3.frac (51291873075945863529) (310157267060401787173225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F03LogY ^ 2) = (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) := pow_two q11EdgeS004G007082F03LogY
  have hBridge10 : (q11EdgeS004G007082F03LogY ^ 2) = N3.frac (51291873075945863529) (310157267060401787173225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51291873075945863529 : Int) * (310157267060401787173225 : Int) = (51291873075945863529 : Int) * 1 * 310157267060401787173225 := rfl
  have hBridge15 : (q11EdgeS004G007082F03LogP0 * (q11EdgeS004G007082F03LogY ^ 2)) = N3.frac (51291873075945863529) (310157267060401787173225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51291873075945863529 : Int) * 310157267060401787173225 = (51291873075945863529 : Int) * 310157267060401787173225 := rfl
  have hBridge19 : (q11EdgeS004G007082F03LogP0 * (q11EdgeS004G007082F03LogY ^ 2)) = q11EdgeS004G007082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F03LogY ^ 2) 0 q11EdgeS004G007082F03LogP0 q11EdgeS004G007082F03LogP1 q11EdgeS004G007082F03LogP0_exact hBridge19
theorem q11EdgeS004G007082F03LogP2_exact : (q11EdgeS004G007082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G007082F03LogP2 := by
  have hBridge1 : q11EdgeS004G007082F03LogP2 = N3.frac (2630856243638940179777373821165492333841) (96197530310377395466774619045869568136156900625) := rfl
  have hBridge2 : q11EdgeS004G007082F03LogP1 = N3.frac (51291873075945863529) (310157267060401787173225) := rfl
  have hBridge3 : q11EdgeS004G007082F03LogY = N3.frac (7161834477) (556917648365) := rfl
  have hInt4 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7161834477 : Int) * (7161834477 : Int) * (310157267060401787173225 : Int) = (51291873075945863529 : Int) * 556917648365 * 556917648365 := rfl
  have hBridge8 : (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) = N3.frac (51291873075945863529) (310157267060401787173225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F03LogY ^ 2) = (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) := pow_two q11EdgeS004G007082F03LogY
  have hBridge10 : (q11EdgeS004G007082F03LogY ^ 2) = N3.frac (51291873075945863529) (310157267060401787173225) := hBridge9.trans hBridge8
  have hInt11 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96197530310377395466774619045869568136156900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51291873075945863529 : Int) * (51291873075945863529 : Int) * (96197530310377395466774619045869568136156900625 : Int) = (2630856243638940179777373821165492333841 : Int) * 310157267060401787173225 * 310157267060401787173225 := rfl
  have hBridge15 : (q11EdgeS004G007082F03LogP1 * (q11EdgeS004G007082F03LogY ^ 2)) = N3.frac (2630856243638940179777373821165492333841) (96197530310377395466774619045869568136156900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96197530310377395466774619045869568136156900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96197530310377395466774619045869568136156900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2630856243638940179777373821165492333841 : Int) * 96197530310377395466774619045869568136156900625 = (2630856243638940179777373821165492333841 : Int) * 96197530310377395466774619045869568136156900625 := rfl
  have hBridge19 : (q11EdgeS004G007082F03LogP1 * (q11EdgeS004G007082F03LogY ^ 2)) = q11EdgeS004G007082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F03LogY ^ 2) 1 q11EdgeS004G007082F03LogP1 q11EdgeS004G007082F03LogP2 q11EdgeS004G007082F03LogP1_exact hBridge19
theorem q11EdgeS004G007082F03LogP3_exact : (q11EdgeS004G007082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G007082F03LogP3 := by
  have hBridge1 : q11EdgeS004G007082F03LogP3 = N3.frac (134941544529788226799558751552312302594097906702984294384889) (29836363099026817468950281666847063337927498449603483925517195985765625) := rfl
  have hBridge2 : q11EdgeS004G007082F03LogP2 = N3.frac (2630856243638940179777373821165492333841) (96197530310377395466774619045869568136156900625) := rfl
  have hBridge3 : q11EdgeS004G007082F03LogY = N3.frac (7161834477) (556917648365) := rfl
  have hInt4 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7161834477 : Int) * (7161834477 : Int) * (310157267060401787173225 : Int) = (51291873075945863529 : Int) * 556917648365 * 556917648365 := rfl
  have hBridge8 : (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) = N3.frac (51291873075945863529) (310157267060401787173225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F03LogY ^ 2) = (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) := pow_two q11EdgeS004G007082F03LogY
  have hBridge10 : (q11EdgeS004G007082F03LogY ^ 2) = N3.frac (51291873075945863529) (310157267060401787173225) := hBridge9.trans hBridge8
  have hInt11 : (96197530310377395466774619045869568136156900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29836363099026817468950281666847063337927498449603483925517195985765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2630856243638940179777373821165492333841 : Int) * (51291873075945863529 : Int) * (29836363099026817468950281666847063337927498449603483925517195985765625 : Int) = (134941544529788226799558751552312302594097906702984294384889 : Int) * 96197530310377395466774619045869568136156900625 * 310157267060401787173225 := rfl
  have hBridge15 : (q11EdgeS004G007082F03LogP2 * (q11EdgeS004G007082F03LogY ^ 2)) = N3.frac (134941544529788226799558751552312302594097906702984294384889) (29836363099026817468950281666847063337927498449603483925517195985765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29836363099026817468950281666847063337927498449603483925517195985765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29836363099026817468950281666847063337927498449603483925517195985765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134941544529788226799558751552312302594097906702984294384889 : Int) * 29836363099026817468950281666847063337927498449603483925517195985765625 = (134941544529788226799558751552312302594097906702984294384889 : Int) * 29836363099026817468950281666847063337927498449603483925517195985765625 := rfl
  have hBridge19 : (q11EdgeS004G007082F03LogP2 * (q11EdgeS004G007082F03LogY ^ 2)) = q11EdgeS004G007082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F03LogY ^ 2) 2 q11EdgeS004G007082F03LogP2 q11EdgeS004G007082F03LogP3 q11EdgeS004G007082F03LogP2_exact hBridge19
theorem q11EdgeS004G007082F03LogP4_exact : (q11EdgeS004G007082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G007082F03LogP4 := by
  have hBridge1 : q11EdgeS004G007082F03LogP4 = N3.frac (6921404574693994571149937088449944863803567417374431451913759265482140993813281) (9253964837815977719807958454545824154757304186328342137525115857908014192314061587806125390625) := rfl
  have hBridge2 : q11EdgeS004G007082F03LogP3 = N3.frac (134941544529788226799558751552312302594097906702984294384889) (29836363099026817468950281666847063337927498449603483925517195985765625) := rfl
  have hBridge3 : q11EdgeS004G007082F03LogY = N3.frac (7161834477) (556917648365) := rfl
  have hInt4 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7161834477 : Int) * (7161834477 : Int) * (310157267060401787173225 : Int) = (51291873075945863529 : Int) * 556917648365 * 556917648365 := rfl
  have hBridge8 : (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) = N3.frac (51291873075945863529) (310157267060401787173225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F03LogY ^ 2) = (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) := pow_two q11EdgeS004G007082F03LogY
  have hBridge10 : (q11EdgeS004G007082F03LogY ^ 2) = N3.frac (51291873075945863529) (310157267060401787173225) := hBridge9.trans hBridge8
  have hInt11 : (29836363099026817468950281666847063337927498449603483925517195985765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9253964837815977719807958454545824154757304186328342137525115857908014192314061587806125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134941544529788226799558751552312302594097906702984294384889 : Int) * (51291873075945863529 : Int) * (9253964837815977719807958454545824154757304186328342137525115857908014192314061587806125390625 : Int) = (6921404574693994571149937088449944863803567417374431451913759265482140993813281 : Int) * 29836363099026817468950281666847063337927498449603483925517195985765625 * 310157267060401787173225 := rfl
  have hBridge15 : (q11EdgeS004G007082F03LogP3 * (q11EdgeS004G007082F03LogY ^ 2)) = N3.frac (6921404574693994571149937088449944863803567417374431451913759265482140993813281) (9253964837815977719807958454545824154757304186328342137525115857908014192314061587806125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9253964837815977719807958454545824154757304186328342137525115857908014192314061587806125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9253964837815977719807958454545824154757304186328342137525115857908014192314061587806125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6921404574693994571149937088449944863803567417374431451913759265482140993813281 : Int) * 9253964837815977719807958454545824154757304186328342137525115857908014192314061587806125390625 = (6921404574693994571149937088449944863803567417374431451913759265482140993813281 : Int) * 9253964837815977719807958454545824154757304186328342137525115857908014192314061587806125390625 := rfl
  have hBridge19 : (q11EdgeS004G007082F03LogP3 * (q11EdgeS004G007082F03LogY ^ 2)) = q11EdgeS004G007082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F03LogY ^ 2) 3 q11EdgeS004G007082F03LogP3 q11EdgeS004G007082F03LogP4 q11EdgeS004G007082F03LogP3_exact hBridge19
theorem q11EdgeS004G007082F03LogP5_exact : (q11EdgeS004G007082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G007082F03LogP5 := by
  have hBridge1 : q11EdgeS004G007082F03LogP5 = N3.frac (355011804952475430664818435735184341527569991692907554422035701738690946676430555068192872133728649) (2870184443570057913150796449570735274092170170343063475380374929877753841257812081066875120610708123562539117666015625) := rfl
  have hBridge2 : q11EdgeS004G007082F03LogP4 = N3.frac (6921404574693994571149937088449944863803567417374431451913759265482140993813281) (9253964837815977719807958454545824154757304186328342137525115857908014192314061587806125390625) := rfl
  have hBridge3 : q11EdgeS004G007082F03LogY = N3.frac (7161834477) (556917648365) := rfl
  have hInt4 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7161834477 : Int) * (7161834477 : Int) * (310157267060401787173225 : Int) = (51291873075945863529 : Int) * 556917648365 * 556917648365 := rfl
  have hBridge8 : (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) = N3.frac (51291873075945863529) (310157267060401787173225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F03LogY ^ 2) = (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) := pow_two q11EdgeS004G007082F03LogY
  have hBridge10 : (q11EdgeS004G007082F03LogY ^ 2) = N3.frac (51291873075945863529) (310157267060401787173225) := hBridge9.trans hBridge8
  have hInt11 : (9253964837815977719807958454545824154757304186328342137525115857908014192314061587806125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2870184443570057913150796449570735274092170170343063475380374929877753841257812081066875120610708123562539117666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6921404574693994571149937088449944863803567417374431451913759265482140993813281 : Int) * (51291873075945863529 : Int) * (2870184443570057913150796449570735274092170170343063475380374929877753841257812081066875120610708123562539117666015625 : Int) = (355011804952475430664818435735184341527569991692907554422035701738690946676430555068192872133728649 : Int) * 9253964837815977719807958454545824154757304186328342137525115857908014192314061587806125390625 * 310157267060401787173225 := rfl
  have hBridge15 : (q11EdgeS004G007082F03LogP4 * (q11EdgeS004G007082F03LogY ^ 2)) = N3.frac (355011804952475430664818435735184341527569991692907554422035701738690946676430555068192872133728649) (2870184443570057913150796449570735274092170170343063475380374929877753841257812081066875120610708123562539117666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2870184443570057913150796449570735274092170170343063475380374929877753841257812081066875120610708123562539117666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2870184443570057913150796449570735274092170170343063475380374929877753841257812081066875120610708123562539117666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (355011804952475430664818435735184341527569991692907554422035701738690946676430555068192872133728649 : Int) * 2870184443570057913150796449570735274092170170343063475380374929877753841257812081066875120610708123562539117666015625 = (355011804952475430664818435735184341527569991692907554422035701738690946676430555068192872133728649 : Int) * 2870184443570057913150796449570735274092170170343063475380374929877753841257812081066875120610708123562539117666015625 := rfl
  have hBridge19 : (q11EdgeS004G007082F03LogP4 * (q11EdgeS004G007082F03LogY ^ 2)) = q11EdgeS004G007082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F03LogY ^ 2) 4 q11EdgeS004G007082F03LogP4 q11EdgeS004G007082F03LogP5 q11EdgeS004G007082F03LogP4_exact hBridge19
theorem q11EdgeS004G007082F03LogP6_exact : (q11EdgeS004G007082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G007082F03LogP6 := by
  have hBridge1 : q11EdgeS004G007082F03LogP6 = N3.frac (18209220440084818915384838161783539539128312797834227262260864420395879097789618779273266193043144036688280014871542321) (890208562976969155282994243557384763825797914568521518782930488411283096520656308249444518197425224072392181082266908697848326577617431640625) := rfl
  have hBridge2 : q11EdgeS004G007082F03LogP5 = N3.frac (355011804952475430664818435735184341527569991692907554422035701738690946676430555068192872133728649) (2870184443570057913150796449570735274092170170343063475380374929877753841257812081066875120610708123562539117666015625) := rfl
  have hBridge3 : q11EdgeS004G007082F03LogY = N3.frac (7161834477) (556917648365) := rfl
  have hInt4 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7161834477 : Int) * (7161834477 : Int) * (310157267060401787173225 : Int) = (51291873075945863529 : Int) * 556917648365 * 556917648365 := rfl
  have hBridge8 : (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) = N3.frac (51291873075945863529) (310157267060401787173225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F03LogY ^ 2) = (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) := pow_two q11EdgeS004G007082F03LogY
  have hBridge10 : (q11EdgeS004G007082F03LogY ^ 2) = N3.frac (51291873075945863529) (310157267060401787173225) := hBridge9.trans hBridge8
  have hInt11 : (2870184443570057913150796449570735274092170170343063475380374929877753841257812081066875120610708123562539117666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (890208562976969155282994243557384763825797914568521518782930488411283096520656308249444518197425224072392181082266908697848326577617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355011804952475430664818435735184341527569991692907554422035701738690946676430555068192872133728649 : Int) * (51291873075945863529 : Int) * (890208562976969155282994243557384763825797914568521518782930488411283096520656308249444518197425224072392181082266908697848326577617431640625 : Int) = (18209220440084818915384838161783539539128312797834227262260864420395879097789618779273266193043144036688280014871542321 : Int) * 2870184443570057913150796449570735274092170170343063475380374929877753841257812081066875120610708123562539117666015625 * 310157267060401787173225 := rfl
  have hBridge15 : (q11EdgeS004G007082F03LogP5 * (q11EdgeS004G007082F03LogY ^ 2)) = N3.frac (18209220440084818915384838161783539539128312797834227262260864420395879097789618779273266193043144036688280014871542321) (890208562976969155282994243557384763825797914568521518782930488411283096520656308249444518197425224072392181082266908697848326577617431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (890208562976969155282994243557384763825797914568521518782930488411283096520656308249444518197425224072392181082266908697848326577617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (890208562976969155282994243557384763825797914568521518782930488411283096520656308249444518197425224072392181082266908697848326577617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18209220440084818915384838161783539539128312797834227262260864420395879097789618779273266193043144036688280014871542321 : Int) * 890208562976969155282994243557384763825797914568521518782930488411283096520656308249444518197425224072392181082266908697848326577617431640625 = (18209220440084818915384838161783539539128312797834227262260864420395879097789618779273266193043144036688280014871542321 : Int) * 890208562976969155282994243557384763825797914568521518782930488411283096520656308249444518197425224072392181082266908697848326577617431640625 := rfl
  have hBridge19 : (q11EdgeS004G007082F03LogP5 * (q11EdgeS004G007082F03LogY ^ 2)) = q11EdgeS004G007082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F03LogY ^ 2) 5 q11EdgeS004G007082F03LogP5 q11EdgeS004G007082F03LogP6 q11EdgeS004G007082F03LogP5_exact hBridge19
def q11EdgeS004G007082F03LogPositive : QI := ⟨((3838897422597 : Rat) / 1099511627776), ((3838897422599 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G007082F03LogPositive_exact : logPos q11EdgeS004G007082F03LogArgument q11EdgeS004G007082F03LogK = q11EdgeS004G007082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G007082F03LogArgument q11EdgeS004G007082F03LogK q11EdgeS004G007082F03LogDown q11EdgeS004G007082F03LogUp q11EdgeS004G007082F03LogY q11EdgeS004G007082F03LogH0 q11EdgeS004G007082F03LogP6 q11EdgeS004G007082F03LogPositive
    q11EdgeS004G007082F03LogDown_exact q11EdgeS004G007082F03LogUp_exact q11EdgeS004G007082F03LogY_exact q11EdgeS004G007082F03LogH0_exact q11EdgeS004G007082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F03LogDown = N3.frac (282039741421) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G007082F03LogUp = N3.frac (1128158965685) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082F03LogY = N3.frac (7161834477) (556917648365) := rfl
  have hBridge7 : q11EdgeS004G007082F03LogH0 = N3.frac (31573769447010111091514429793307848694636325650862722348369163775033721297093708198356016267595280505986796061109077924) (31572028879270637044658760945278088015013871873773698229184124228655292253835932891735626326717789359187930294326171875) := rfl
  have hBridge8 : q11EdgeS004G007082F03LogP6 = N3.frac (18209220440084818915384838161783539539128312797834227262260864420395879097789618779273266193043144036688280014871542321) (890208562976969155282994243557384763825797914568521518782930488411283096520656308249444518197425224072392181082266908697848326577617431640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (282039741421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282039741420 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G007082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (556917648365 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556917648364 rfl
  have hInt15 : (0 : Int) * 556917648365 ≤ (7161834477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7161834477 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G007082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31572028879270637044658760945278088015013871873773698229184124228655292253835932891735626326717789359187930294326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17583020077555269679306810629538977228285016336795464135986387278014724908218108396601359157166054418930362445607673942897802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7161834477 : Int) * (31573769447010111091514429793307848694636325650862722348369163775033721297093708198356016267595280505986796061109077924 : Int) * (17583020077555269679306810629538977228285016336795464135986387278014724908218108396601359157166054418930362445607673942897802734375 : Int) = (226126110594446238182808145436708134655945882022948109708628681847695977023134879274763672025636737810262240937218793133782785748 : Int) * 556917648365 * 31572028879270637044658760945278088015013871873773698229184124228655292253835932891735626326717789359187930294326171875 := rfl
  have hBridge21 : (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogH0) = N3.frac (226126110594446238182808145436708134655945882022948109708628681847695977023134879274763672025636737810262240937218793133782785748) (17583020077555269679306810629538977228285016336795464135986387278014724908218108396601359157166054418930362445607673942897802734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (17583020077555269679306810629538977228285016336795464135986387278014724908218108396601359157166054418930362445607673942897802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17583020077555269679306810629538977228285016336795464135986387278014724908218108396601359157166054418930362445607673942897802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (226126110594446238182808145436708134655945882022948109708628681847695977023134879274763672025636737810262240937218793133782785748 : Int) * (17583020077555269679306810629538977228285016336795464135986387278014724908218108396601359157166054418930362445607673942897802734375 : Int) = (452252221188892476365616290873416269311891764045896219417257363695391954046269758549527344051273475620524481874437586267565571496 : Int) * 1 * 17583020077555269679306810629538977228285016336795464135986387278014724908218108396601359157166054418930362445607673942897802734375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogH0)) = N3.frac (452252221188892476365616290873416269311891764045896219417257363695391954046269758549527344051273475620524481874437586267565571496) (17583020077555269679306810629538977228285016336795464135986387278014724908218108396601359157166054418930362445607673942897802734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (890208562976969155282994243557384763825797914568521518782930488411283096520656308249444518197425224072392181082266908697848326577617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (495772859447519665615345670197810774599344295101222177895487824509272667046559224836683190892050504588329842008349327395263854373057228673928018798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7161834477 : Int) * (18209220440084818915384838161783539539128312797834227262260864420395879097789618779273266193043144036688280014871542321 : Int) * (495772859447519665615345670197810774599344295101222177895487824509272667046559224836683190892050504588329842008349327395263854373057228673928018798828125 : Int) = (130411422747092568912504879670126657282421841122369499737513179773813828911273346266085930825734926510431076712337084520702401117 : Int) * 556917648365 * 890208562976969155282994243557384763825797914568521518782930488411283096520656308249444518197425224072392181082266908697848326577617431640625 := rfl
  have hBridge31 : (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogP6) = N3.frac (130411422747092568912504879670126657282421841122369499737513179773813828911273346266085930825734926510431076712337084520702401117) (495772859447519665615345670197810774599344295101222177895487824509272667046559224836683190892050504588329842008349327395263854373057228673928018798828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (556917648365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (7161834477 : Int) * (7161834477 : Int) * (310157267060401787173225 : Int) = (51291873075945863529 : Int) * 556917648365 * 556917648365 := rfl
  have hBridge36 : (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) = N3.frac (51291873075945863529) (310157267060401787173225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G007082F03LogY ^ 2) = (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogY) := pow_two q11EdgeS004G007082F03LogY
  have hBridge38 : (q11EdgeS004G007082F03LogY ^ 2) = N3.frac (51291873075945863529) (310157267060401787173225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 310157267060401787173225 - (51291873075945863529 : Int) * 1) * (310157267060401787173225 : Int) = (310105975187325841309696 : Int) * 1 * 310157267060401787173225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G007082F03LogY ^ 2)) = N3.frac (310105975187325841309696) (310157267060401787173225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (495772859447519665615345670197810774599344295101222177895487824509272667046559224836683190892050504588329842008349327395263854373057228673928018798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (310157267060401787173225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (495690871626236959007517539728186702789895722300629867831590654297777159498546487750127670886925816939863213592195186402522658878459677664870400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (310105975187325841309696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (130411422747092568912504879670126657282421841122369499737513179773813828911273346266085930825734926510431076712337084520702401117 : Int) * 310157267060401787173225 * (495690871626236959007517539728186702789895722300629867831590654297777159498546487750127670886925816939863213592195186402522658878459677664870400000000000 : Int) = (130411422747092568912504879670126657282421841122369499737513179773813828911273346266085930825734926510431076712337084520702401117 : Int) * 495772859447519665615345670197810774599344295101222177895487824509272667046559224836683190892050504588329842008349327395263854373057228673928018798828125 * (310105975187325841309696 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogP6) / ((1 : Rat) - (q11EdgeS004G007082F03LogY ^ 2))) = N3.frac (130411422747092568912504879670126657282421841122369499737513179773813828911273346266085930825734926510431076712337084520702401117) (495690871626236959007517539728186702789895722300629867831590654297777159498546487750127670886925816939863213592195186402522658878459677664870400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (495690871626236959007517539728186702789895722300629867831590654297777159498546487750127670886925816939863213592195186402522658878459677664870400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (247845435813118479503758769864093351394947861150314933915795327148888579749273243875063835443462908469931606796097593201261329439229838832435200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (130411422747092568912504879670126657282421841122369499737513179773813828911273346266085930825734926510431076712337084520702401117 : Int) * (247845435813118479503758769864093351394947861150314933915795327148888579749273243875063835443462908469931606796097593201261329439229838832435200000000000 : Int) = (130411422747092568912504879670126657282421841122369499737513179773813828911273346266085930825734926510431076712337084520702401117 : Int) * 1 * 495690871626236959007517539728186702789895722300629867831590654297777159498546487750127670886925816939863213592195186402522658878459677664870400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogP6) / ((1 : Rat) - (q11EdgeS004G007082F03LogY ^ 2)))) = N3.frac (130411422747092568912504879670126657282421841122369499737513179773813828911273346266085930825734926510431076712337084520702401117) (247845435813118479503758769864093351394947861150314933915795327148888579749273243875063835443462908469931606796097593201261329439229838832435200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G007082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G007082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G007082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G007082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1128158965685 : Int) * 274877906944 - (282039741421 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G007082F03LogUp - q11EdgeS004G007082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1128158965684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (282039741421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1128158965684 : Int) = (1 : Int) * 1099511627776 * (282039741421 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G007082F03LogUp - q11EdgeS004G007082F03LogDown) / q11EdgeS004G007082F03LogDown) = N3.frac (1) (1128158965684) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (17583020077555269679306810629538977228285016336795464135986387278014724908218108396601359157166054418930362445607673942897802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (247845435813118479503758769864093351394947861150314933915795327148888579749273243875063835443462908469931606796097593201261329439229838832435200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2726299793944303274541346468505026865344426472653464273073748598637774377242005682625702189878091993169247674757073525213874623831528227156787200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((452252221188892476365616290873416269311891764045896219417257363695391954046269758549527344051273475620524481874437586267565571496 : Int) * 247845435813118479503758769864093351394947861150314933915795327148888579749273243875063835443462908469931606796097593201261329439229838832435200000000000 - (130411422747092568912504879670126657282421841122369499737513179773813828911273346266085930825734926510431076712337084520702401117 : Int) * 17583020077555269679306810629538977228285016336795464135986387278014724908218108396601359157166054418930362445607673942897802734375) * (2726299793944303274541346468505026865344426472653464273073748598637774377242005682625702189878091993169247674757073525213874623831528227156787200000000000 : Int) = (70123058041207844185954517096480428635499964743417995013214508486600286962004277710709840472707636077989595928737532415879515064839605801997179956600321 : Int) * 17583020077555269679306810629538977228285016336795464135986387278014724908218108396601359157166054418930362445607673942897802734375 * 247845435813118479503758769864093351394947861150314933915795327148888579749273243875063835443462908469931606796097593201261329439229838832435200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogP6) / ((1 : Rat) - (q11EdgeS004G007082F03LogY ^ 2))))) = N3.frac (70123058041207844185954517096480428635499964743417995013214508486600286962004277710709840472707636077989595928737532415879515064839605801997179956600321) (2726299793944303274541346468505026865344426472653464273073748598637774377242005682625702189878091993169247674757073525213874623831528227156787200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G007082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2726299793944303274541346468505026865344426472653464273073748598637774377242005682625702189878091993169247674757073525213874623831528227156787200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5324804285047467333088567321298880596375832954401297408347165231714403080550792348878324589605648424158686864759909228933348874670953568665600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((70123058041207844185954517096480428635499964743417995013214508486600286962004277710709840472707636077989595928737532415879515064839605801997179956600321 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 2726299793944303274541346468505026865344426472653464273073748598637774377242005682625702189878091993169247674757073525213874623831528227156787200000000000) * (5324804285047467333088567321298880596375832954401297408347165231714403080550792348878324589605648424158686864759909228933348874670953568665600000000000000000000 : Int) = (18591324483807570725917355872988816604801527780478144068562613440188284659943867093429021402108268064156483537987449660437395613092328947727690007487233740972901 : Int) * 2726299793944303274541346468505026865344426472653464273073748598637774377242005682625702189878091993169247674757073525213874623831528227156787200000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogP6) / ((1 : Rat) - (q11EdgeS004G007082F03LogY ^ 2))))) + ((q11EdgeS004G007082F03LogK : Rat) * L2.lo)) = N3.frac (18591324483807570725917355872988816604801527780478144068562613440188284659943867093429021402108268064156483537987449660437395613092328947727690007487233740972901) (5324804285047467333088567321298880596375832954401297408347165231714403080550792348878324589605648424158686864759909228933348874670953568665600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (17583020077555269679306810629538977228285016336795464135986387278014724908218108396601359157166054418930362445607673942897802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (247845435813118479503758769864093351394947861150314933915795327148888579749273243875063835443462908469931606796097593201261329439229838832435200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (545259958788860654908269293701005373068885294530692854614749719727554875448401136525140437975618398633849534951414705042774924766305645431357440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((452252221188892476365616290873416269311891764045896219417257363695391954046269758549527344051273475620524481874437586267565571496 : Int) * 247845435813118479503758769864093351394947861150314933915795327148888579749273243875063835443462908469931606796097593201261329439229838832435200000000000 + (130411422747092568912504879670126657282421841122369499737513179773813828911273346266085930825734926510431076712337084520702401117 : Int) * 17583020077555269679306810629538977228285016336795464135986387278014724908218108396601359157166054418930362445607673942897802734375) * (545259958788860654908269293701005373068885294530692854614749719727554875448401136525140437975618398633849534951414705042774924766305645431357440000000000 : Int) = (14024611608241568837191477229556172934403207970154147559934944353420995818199700600132972875388736818321489963843139716852548909705455443571327081884979 : Int) * 17583020077555269679306810629538977228285016336795464135986387278014724908218108396601359157166054418930362445607673942897802734375 * 247845435813118479503758769864093351394947861150314933915795327148888579749273243875063835443462908469931606796097593201261329439229838832435200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogP6) / ((1 : Rat) - (q11EdgeS004G007082F03LogY ^ 2))))) = N3.frac (14024611608241568837191477229556172934403207970154147559934944353420995818199700600132972875388736818321489963843139716852548909705455443571327081884979) (545259958788860654908269293701005373068885294530692854614749719727554875448401136525140437975618398633849534951414705042774924766305645431357440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (545259958788860654908269293701005373068885294530692854614749719727554875448401136525140437975618398633849534951414705042774924766305645431357440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1128158965684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (545259958788860654908269293701005373068885294530692854614749719727554875448401136525140437975618398633849534951414705042774924766305645431357440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((14024611608241568837191477229556172934403207970154147559934944353420995818199700600132972875388736818321489963843139716852548909705455443571327081884979 : Int) * 1128158965684 + (1 : Int) * 545259958788860654908269293701005373068885294530692854614749719727554875448401136525140437975618398633849534951414705042774924766305645431357440000000000) * (545259958788860654908269293701005373068885294530692854614749719727554875448401136525140437975618398633849534951414705042774924766305645431357440000000000 : Int) = (14024611608724887212858749337748705155868392474171893936468462688814291370585388301171266489458406163148231261575377732886542755666271022543487081884979 : Int) * 545259958788860654908269293701005373068885294530692854614749719727554875448401136525140437975618398633849534951414705042774924766305645431357440000000000 * 1128158965684 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogP6) / ((1 : Rat) - (q11EdgeS004G007082F03LogY ^ 2))))) + ((q11EdgeS004G007082F03LogUp - q11EdgeS004G007082F03LogDown) / q11EdgeS004G007082F03LogDown)) = N3.frac (14024611608724887212858749337748705155868392474171893936468462688814291370585388301171266489458406163148231261575377732886542755666271022543487081884979) (545259958788860654908269293701005373068885294530692854614749719727554875448401136525140437975618398633849534951414705042774924766305645431357440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G007082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (545259958788860654908269293701005373068885294530692854614749719727554875448401136525140437975618398633849534951414705042774924766305645431357440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5324804285047467333088567321298880596375832954401297408347165231714403080550792348878324589605648424158686864759909228933348874670953568665600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((14024611608724887212858749337748705155868392474171893936468462688814291370585388301171266489458406163148231261575377732886542755666271022543487081884979 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 545259958788860654908269293701005373068885294530692854614749719727554875448401136525140437975618398633849534951414705042774924766305645431357440000000000) * (5324804285047467333088567321298880596375832954401297408347165231714403080550792348878324589605648424158686864759909228933348874670953568665600000000000000000000 : Int) = (18591324483812290631956361202211442803076037018700735101757632849017852025678811247312488909648882171873046177300984457731144513653417066744857250791886504909979 : Int) * 545259958788860654908269293701005373068885294530692854614749719727554875448401136525140437975618398633849534951414705042774924766305645431357440000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogP6) / ((1 : Rat) - (q11EdgeS004G007082F03LogY ^ 2))))) + ((q11EdgeS004G007082F03LogUp - q11EdgeS004G007082F03LogDown) / q11EdgeS004G007082F03LogDown)) + ((q11EdgeS004G007082F03LogK : Rat) * L2.hi)) = N3.frac (18591324483812290631956361202211442803076037018700735101757632849017852025678811247312488909648882171873046177300984457731144513653417066744857250791886504909979) (5324804285047467333088567321298880596375832954401297408347165231714403080550792348878324589605648424158686864759909228933348874670953568665600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5324804285047467333088567321298880596375832954401297408347165231714403080550792348878324589605648424158686864759909228933348874670953568665600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3838897422597 : Int) * 5324804285047467333088567321298880596375832954401297408347165231714403080550792348878324589605648424158686864759909228933348874670953568665600000000000000000000 ≤ (18591324483807570725917355872988816604801527780478144068562613440188284659943867093429021402108268064156483537987449660437395613092328947727690007487233740972901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 881392409383521498214151660826119535052132279930010378363812851338205429197304354112145273133981981914061038472704219094067084286555944054798076504324414898176 rfl
  have hInt114 : (18591324483807570725917355872988816604801527780478144068562613440188284659943867093429021402108268064156483537987449660437395613092328947727690007487233740972901 : Int) * 1099511627776 < ((3838897422597 : Int)+1) * 5324804285047467333088567321298880596375832954401297408347165231714403080550792348878324589605648424158686864759909228933348874670953568665600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4443411875663945834874415660472761061323700674471287029983352380376197651353487994766179316471666442244625826287205009839281790384397624610801923495675585101823 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogP6) / ((1 : Rat) - (q11EdgeS004G007082F03LogY ^ 2))))) + ((q11EdgeS004G007082F03LogK : Rat) * L2.lo))) = N3.frac (3838897422597) 1099511627776 := root129_rdn_cert (3838897422597 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5324804285047467333088567321298880596375832954401297408347165231714403080550792348878324589605648424158686864759909228933348874670953568665600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3838897422599 : Int)-1) * 5324804285047467333088567321298880596375832954401297408347165231714403080550792348878324589605648424158686864759909228933348874670953568665600000000000000000000 < (18591324483812290631956361202211442803076037018700735101757632849017852025678811247312488909648882171873046177300984457731144513653417066744857250791886504909979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 746179696232576246634096293915413944347123250126153228127488876700575549512903036419992689635923544846790374580848275493075675955179349714596027418426635976703 rfl
  have hInt118 : (18591324483812290631956361202211442803076037018700735101757632849017852025678811247312488909648882171873046177300984457731144513653417066744857250791886504909979 : Int) * 1099511627776 ≤ (3838897422599 : Int) * 5324804285047467333088567321298880596375832954401297408347165231714403080550792348878324589605648424158686864759909228933348874670953568665600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4578624588814891086454471027383466652028709704275144180219676355013827531037889312458331899969724879311896490179060953440273198715774218951003972581573364023296 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogP6) / ((1 : Rat) - (q11EdgeS004G007082F03LogY ^ 2))))) + ((q11EdgeS004G007082F03LogUp - q11EdgeS004G007082F03LogDown) / q11EdgeS004G007082F03LogDown)) + ((q11EdgeS004G007082F03LogK : Rat) * L2.hi))) = N3.frac (3838897422599) 1099511627776 := root129_rup_cert (3838897422599 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G007082F03LogPositive.lo = N3.frac (3838897422597) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G007082F03LogPositive.hi = N3.frac (3838897422599) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3838897422597 : Int) * 1099511627776 = (3838897422597 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogP6) / ((1 : Rat) - (q11EdgeS004G007082F03LogY ^ 2))))) + ((q11EdgeS004G007082F03LogK : Rat) * L2.lo))) = q11EdgeS004G007082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3838897422599 : Int) * 1099511627776 = (3838897422599 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082F03LogY * q11EdgeS004G007082F03LogP6) / ((1 : Rat) - (q11EdgeS004G007082F03LogY ^ 2))))) + ((q11EdgeS004G007082F03LogUp - q11EdgeS004G007082F03LogDown) / q11EdgeS004G007082F03LogDown)) + ((q11EdgeS004G007082F03LogK : Rat) * L2.hi))) = q11EdgeS004G007082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G007082F03LogValue : QI := ⟨((3838897422597 : Rat) / 1099511627776), ((3838897422599 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G007082F03LogValue_exact : logI q11EdgeS004G007082F03LogArgument = q11EdgeS004G007082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G007082F03LogArgument q11EdgeS004G007082F03LogK q11EdgeS004G007082F03LogPositive q11EdgeS004G007082F03LogValue q11EdgeS004G007082F03LogK_exact q11EdgeS004G007082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F03LogArgument = N3.frac (1560390171884717156409246320451909238178281) (47523974624823898854523964213232025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (47523974624823898854523964213232025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47523974624823898854523964213232024999999 rfl
  have hInt7 : (0 : Int) * 47523974624823898854523964213232025000000 < (1560390171884717156409246320451909238178281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1560390171884717156409246320451909238178280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G007082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082F03LogPositive.lo = N3.frac (3838897422597) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G007082F03LogPositive.hi = N3.frac (3838897422599) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G007082F03LogValue.lo = N3.frac (3838897422597) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G007082F03LogValue.hi = N3.frac (3838897422599) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3838897422597 : Int) * 1099511627776 = (3838897422597 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G007082F03LogPositive.lo = q11EdgeS004G007082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3838897422599 : Int) * 1099511627776 = (3838897422599 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G007082F03LogPositive.hi = q11EdgeS004G007082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G007082F03AtanMagnitude : Rat := ((1241576205041797591341 : Rat) / 137399777870000000000)
def q11EdgeS004G007082F03AtanReduced : Rat := ((137399777870000000000 : Rat) / 1241576205041797591341)
def q11EdgeS004G007082F03AtanRatio : Rat := ((137399777870000000000 : Rat) / 1241576205041797591341)
def q11EdgeS004G007082F03AtanDown : Rat := ((121678115937 : Rat) / 1099511627776)
def q11EdgeS004G007082F03AtanUp : Rat := ((60839057969 : Rat) / 549755813888)
def q11EdgeS004G007082F03AtanIndex : Nat := 0
theorem q11EdgeS004G007082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G007082F03AtanArgument = q11EdgeS004G007082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G007082F03AtanArgument = N3.frac (1241576205041797591341) (137399777870000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (0 : Int) * 137399777870000000000 ≤ (1241576205041797591341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1241576205041797591341 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G007082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G007082F03AtanMagnitude = N3.frac (1241576205041797591341) (137399777870000000000) := rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1241576205041797591341 : Int) * 137399777870000000000 = (1241576205041797591341 : Int) * 137399777870000000000 := rfl
  have hBridge11 : q11EdgeS004G007082F03AtanArgument = q11EdgeS004G007082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G007082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G007082F03AtanMagnitude = q11EdgeS004G007082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G007082F03AtanMagnitude = N3.frac (1241576205041797591341) (137399777870000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (1 : Int) * 137399777870000000000 < (1241576205041797591341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1104176427171797591340 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G007082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1241576205041797591341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1241576205041797591341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 137399777870000000000 * (1241576205041797591341 : Int) = (137399777870000000000 : Int) * 1 * (1241576205041797591341 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G007082F03AtanMagnitude) = N3.frac (137399777870000000000) (1241576205041797591341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G007082F03AtanReduced = N3.frac (137399777870000000000) (1241576205041797591341) := rfl
  have hInt14 : (1241576205041797591341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1241576205041797591341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (137399777870000000000 : Int) * 1241576205041797591341 = (137399777870000000000 : Int) * 1241576205041797591341 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G007082F03AtanMagnitude) = q11EdgeS004G007082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G007082F03AtanIndex_exact : atIdx q11EdgeS004G007082F03AtanReduced = q11EdgeS004G007082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G007082F03AtanReduced = N3.frac (137399777870000000000) (1241576205041797591341) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1241576205041797591341 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1241576205041797591340 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (137399777870000000000 : Int) * 8 < (1 : Int) * 1241576205041797591341 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142377982081797591340 rfl
  have hBridge13 : q11EdgeS004G007082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G007082F03AtanIndex]
theorem q11EdgeS004G007082F03AtanRatio_exact : (q11EdgeS004G007082F03AtanReduced - (q11EdgeS004G007082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G007082F03AtanReduced * ((q11EdgeS004G007082F03AtanIndex : Rat) / 4)) = q11EdgeS004G007082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G007082F03AtanReduced = N3.frac (137399777870000000000) (1241576205041797591341) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G007082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G007082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G007082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G007082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1241576205041797591341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1241576205041797591341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((137399777870000000000 : Int) * 1 - (0 : Int) * 1241576205041797591341) * (1241576205041797591341 : Int) = (137399777870000000000 : Int) * 1241576205041797591341 * 1 := rfl
  have hBridge16 : (q11EdgeS004G007082F03AtanReduced - ((q11EdgeS004G007082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (137399777870000000000) (1241576205041797591341) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1241576205041797591341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137399777870000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1241576205041797591341 * 1 := rfl
  have hBridge22 : (q11EdgeS004G007082F03AtanReduced * ((q11EdgeS004G007082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G007082F03AtanReduced * ((q11EdgeS004G007082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1241576205041797591341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1241576205041797591341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137399777870000000000 : Int) * 1 * (1241576205041797591341 : Int) = (137399777870000000000 : Int) * 1241576205041797591341 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082F03AtanReduced - ((q11EdgeS004G007082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082F03AtanReduced * ((q11EdgeS004G007082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (137399777870000000000) (1241576205041797591341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G007082F03AtanRatio = N3.frac (137399777870000000000) (1241576205041797591341) := rfl
  have hInt35 : (1241576205041797591341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1241576205041797591341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (137399777870000000000 : Int) * 1241576205041797591341 = (137399777870000000000 : Int) * 1241576205041797591341 := rfl
  have hBridge38 : ((q11EdgeS004G007082F03AtanReduced - ((q11EdgeS004G007082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082F03AtanReduced * ((q11EdgeS004G007082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G007082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G007082F03AtanDown_exact : rdn q11EdgeS004G007082F03AtanRatio = q11EdgeS004G007082F03AtanDown := by
  have hBridge1 : q11EdgeS004G007082F03AtanRatio = N3.frac (137399777870000000000) (1241576205041797591341) := rfl
  have hInt2 : 0 < (1241576205041797591341 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (121678115937 : Int) * 1241576205041797591341 ≤ (137399777870000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208190867042454698483 rfl
  have hInt4 : (137399777870000000000 : Int) * 1099511627776 < ((121678115937 : Int)+1) * 1241576205041797591341 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033385337999342892857 rfl
  have hBridge5 : (rdn q11EdgeS004G007082F03AtanRatio) = N3.frac (121678115937) 1099511627776 := root129_rdn_cert (121678115937 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082F03AtanDown = N3.frac (121678115937) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121678115937 : Int) * 1099511627776 = (121678115937 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G007082F03AtanRatio) = q11EdgeS004G007082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G007082F03AtanUp_exact : rup q11EdgeS004G007082F03AtanRatio = q11EdgeS004G007082F03AtanUp := by
  have hBridge1 : q11EdgeS004G007082F03AtanRatio = N3.frac (137399777870000000000) (1241576205041797591341) := rfl
  have hInt2 : 0 < (1241576205041797591341 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((121678115938 : Int)-1) * 1241576205041797591341 < (137399777870000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208190867042454698482 rfl
  have hInt4 : (137399777870000000000 : Int) * 1099511627776 ≤ (121678115938 : Int) * 1241576205041797591341 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1033385337999342892858 rfl
  have hBridge5 : (rup q11EdgeS004G007082F03AtanRatio) = N3.frac (121678115938) 1099511627776 := root129_rup_cert (121678115938 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082F03AtanUp = N3.frac (60839057969) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121678115938 : Int) * 549755813888 = (60839057969 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G007082F03AtanRatio) = q11EdgeS004G007082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G007082F03AtanH0 : Rat := ((141448184328068771737050817387993117257067102260024643235740699837678213493141484896204681585953577114098436179721568526651 : Rat) / (55 * 2 ^ 400))
def q11EdgeS004G007082F03AtanH1 : Rat := ((116623514783480368999279245983819492188869920395533321668607529681344498605969372165465642724990223 : Rat) / (165 * 2 ^ 320))
def q11EdgeS004G007082F03AtanH2 : Rat := ((19266905290169501888023862024436610491732158498911272285942711645770174651 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G007082F03AtanH3 : Rat := ((15924918022339966624860352608141960309047270417031 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G007082F03AtanH4 : Rat := ((13164933940679118801276215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G007082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082F03AtanP1 : Rat := ((14805563897978013387969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G007082F03AtanP2 : Rat := ((219204722337109906025349471297432601713944961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G007082F03AtanP3 : Rat := ((3245449523300609041121697689977069119947588816920362524500005574209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G007082F03AtanP4 : Rat := ((48050710294889450581108800357621337317981057903917892695437880731257476951864529337291521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G007082F03AtanP5 : Rat := ((711417861614215711099651863432926374258317642752476473247472607474761859373793550622456638550499411787427110849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G007082F03AtanP6 : Rat := ((10532942608292150467326168101376668245310518269770721887021182097790511800420143140774911656387483228362236253924134661272071805975681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G007082F03AtanH6_exact : hsum (-q11EdgeS004G007082F03AtanDown ^ 2) 6 0 = q11EdgeS004G007082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G007082F03AtanDown = N3.frac (121678115937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121678115937 : Int) * (121678115937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14805563897978013387969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F03AtanDown ^ 2) = (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) := pow_two q11EdgeS004G007082F03AtanDown
  have hBridge8 : (q11EdgeS004G007082F03AtanDown ^ 2) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F03AtanDown ^ 2)) = N3.frac (-14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G007082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G007082F03AtanH5_exact : hsum (-q11EdgeS004G007082F03AtanDown ^ 2) 5 1 = q11EdgeS004G007082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G007082F03AtanDown = N3.frac (121678115937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121678115937 : Int) * (121678115937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14805563897978013387969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F03AtanDown ^ 2) = (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) := pow_two q11EdgeS004G007082F03AtanDown
  have hBridge8 : (q11EdgeS004G007082F03AtanDown ^ 2) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F03AtanDown ^ 2)) = N3.frac (-14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14805563897978013387969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F03AtanDown ^ 2)) * q11EdgeS004G007082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082F03AtanDown ^ 2)) * q11EdgeS004G007082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082F03AtanDown ^ 2)) * q11EdgeS004G007082F03AtanH6)) = q11EdgeS004G007082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F03AtanDown ^ 2) 5 0 q11EdgeS004G007082F03AtanH6 q11EdgeS004G007082F03AtanH5 q11EdgeS004G007082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c80d7dcfe2599d0c : q11EdgeS004G007082F03AtanH4 = N3.frac (13164933940679118801276215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G007082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F03AtanH4_exact : hsum (-q11EdgeS004G007082F03AtanDown ^ 2) 4 2 = q11EdgeS004G007082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G007082F03AtanDown = N3.frac (121678115937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121678115937 : Int) * (121678115937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14805563897978013387969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F03AtanDown ^ 2) = (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) := pow_two q11EdgeS004G007082F03AtanDown
  have hBridge8 : (q11EdgeS004G007082F03AtanDown ^ 2) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F03AtanDown ^ 2)) = N3.frac (-14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F03AtanH4 = N3.frac (13164933940679118801276215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c80d7dcfe2599d0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14805563897978013387969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14805563897978013387969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F03AtanDown ^ 2)) * q11EdgeS004G007082F03AtanH5) = N3.frac (-14805563897978013387969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14805563897978013387969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13164933940679118801276215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082F03AtanDown ^ 2)) * q11EdgeS004G007082F03AtanH5)) = N3.frac (13164933940679118801276215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13164933940679118801276215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13164933940679118801276215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082F03AtanDown ^ 2)) * q11EdgeS004G007082F03AtanH5)) = q11EdgeS004G007082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F03AtanDown ^ 2) 4 1 q11EdgeS004G007082F03AtanH5 q11EdgeS004G007082F03AtanH4 q11EdgeS004G007082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1e55066b73cd7cd6 : q11EdgeS004G007082F03AtanH3 = N3.frac (15924918022339966624860352608141960309047270417031) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G007082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F03AtanH3_exact : hsum (-q11EdgeS004G007082F03AtanDown ^ 2) 3 3 = q11EdgeS004G007082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G007082F03AtanDown = N3.frac (121678115937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121678115937 : Int) * (121678115937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14805563897978013387969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F03AtanDown ^ 2) = (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) := pow_two q11EdgeS004G007082F03AtanDown
  have hBridge8 : (q11EdgeS004G007082F03AtanDown ^ 2) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F03AtanDown ^ 2)) = N3.frac (-14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F03AtanH3 = N3.frac (15924918022339966624860352608141960309047270417031) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1e55066b73cd7cd6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F03AtanH4 = N3.frac (13164933940679118801276215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c80d7dcfe2599d0c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14805563897978013387969 : Int) * (13164933940679118801276215 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-21657141185709353625740078819593272452569650815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F03AtanDown ^ 2)) * q11EdgeS004G007082F03AtanH4) = N3.frac (-21657141185709353625740078819593272452569650815) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-21657141185709353625740078819593272452569650815 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15924918022339966624860352608141960309047270417031 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082F03AtanDown ^ 2)) * q11EdgeS004G007082F03AtanH4)) = N3.frac (15924918022339966624860352608141960309047270417031) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15924918022339966624860352608141960309047270417031 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15924918022339966624860352608141960309047270417031 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082F03AtanDown ^ 2)) * q11EdgeS004G007082F03AtanH4)) = q11EdgeS004G007082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F03AtanDown ^ 2) 3 2 q11EdgeS004G007082F03AtanH4 q11EdgeS004G007082F03AtanH3 q11EdgeS004G007082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f90ba324bb53b325 : q11EdgeS004G007082F03AtanH2 = N3.frac (19266905290169501888023862024436610491732158498911272285942711645770174651) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G007082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F03AtanH2_exact : hsum (-q11EdgeS004G007082F03AtanDown ^ 2) 2 4 = q11EdgeS004G007082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G007082F03AtanDown = N3.frac (121678115937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121678115937 : Int) * (121678115937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14805563897978013387969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F03AtanDown ^ 2) = (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) := pow_two q11EdgeS004G007082F03AtanDown
  have hBridge8 : (q11EdgeS004G007082F03AtanDown ^ 2) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F03AtanDown ^ 2)) = N3.frac (-14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F03AtanH2 = N3.frac (19266905290169501888023862024436610491732158498911272285942711645770174651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f90ba324bb53b325
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F03AtanH3 = N3.frac (15924918022339966624860352608141960309047270417031) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1e55066b73cd7cd6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14805563897978013387969 : Int) * (15924918022339966624860352608141960309047270417031 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-33682484478545147478482096747098636474032873344107250678991313689728577 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F03AtanDown ^ 2)) * q11EdgeS004G007082F03AtanH3) = N3.frac (-33682484478545147478482096747098636474032873344107250678991313689728577) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-33682484478545147478482096747098636474032873344107250678991313689728577 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19266905290169501888023862024436610491732158498911272285942711645770174651 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082F03AtanDown ^ 2)) * q11EdgeS004G007082F03AtanH3)) = N3.frac (19266905290169501888023862024436610491732158498911272285942711645770174651) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19266905290169501888023862024436610491732158498911272285942711645770174651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19266905290169501888023862024436610491732158498911272285942711645770174651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082F03AtanDown ^ 2)) * q11EdgeS004G007082F03AtanH3)) = q11EdgeS004G007082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F03AtanDown ^ 2) 2 3 q11EdgeS004G007082F03AtanH3 q11EdgeS004G007082F03AtanH2 q11EdgeS004G007082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9b10fbb625a54938 : q11EdgeS004G007082F03AtanH1 = N3.frac (116623514783480368999279245983819492188869920395533321668607529681344498605969372165465642724990223) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G007082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F03AtanH1_exact : hsum (-q11EdgeS004G007082F03AtanDown ^ 2) 1 5 = q11EdgeS004G007082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G007082F03AtanDown = N3.frac (121678115937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121678115937 : Int) * (121678115937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14805563897978013387969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F03AtanDown ^ 2) = (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) := pow_two q11EdgeS004G007082F03AtanDown
  have hBridge8 : (q11EdgeS004G007082F03AtanDown ^ 2) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F03AtanDown ^ 2)) = N3.frac (-14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F03AtanH1 = N3.frac (116623514783480368999279245983819492188869920395533321668607529681344498605969372165465642724990223) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9b10fbb625a54938
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F03AtanH2 = N3.frac (19266905290169501888023862024436610491732158498911272285942711645770174651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f90ba324bb53b325
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-14805563897978013387969 : Int) * (19266905290169501888023862024436610491732158498911272285942711645770174651 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-285257397389895177482315951835291371426276111360860226159919582959195437321952695265757352173819 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F03AtanDown ^ 2)) * q11EdgeS004G007082F03AtanH2) = N3.frac (-285257397389895177482315951835291371426276111360860226159919582959195437321952695265757352173819) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-285257397389895177482315951835291371426276111360860226159919582959195437321952695265757352173819 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116623514783480368999279245983819492188869920395533321668607529681344498605969372165465642724990223 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082F03AtanDown ^ 2)) * q11EdgeS004G007082F03AtanH2)) = N3.frac (116623514783480368999279245983819492188869920395533321668607529681344498605969372165465642724990223) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116623514783480368999279245983819492188869920395533321668607529681344498605969372165465642724990223 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116623514783480368999279245983819492188869920395533321668607529681344498605969372165465642724990223 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082F03AtanDown ^ 2)) * q11EdgeS004G007082F03AtanH2)) = q11EdgeS004G007082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F03AtanDown ^ 2) 1 4 q11EdgeS004G007082F03AtanH2 q11EdgeS004G007082F03AtanH1 q11EdgeS004G007082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c63498e75ee638b0 : q11EdgeS004G007082F03AtanH0 = N3.frac (141448184328068771737050817387993117257067102260024643235740699837678213493141484896204681585953577114098436179721568526651) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G007082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F03AtanH0_exact : hsum (-q11EdgeS004G007082F03AtanDown ^ 2) 0 6 = q11EdgeS004G007082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G007082F03AtanDown = N3.frac (121678115937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121678115937 : Int) * (121678115937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14805563897978013387969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F03AtanDown ^ 2) = (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) := pow_two q11EdgeS004G007082F03AtanDown
  have hBridge8 : (q11EdgeS004G007082F03AtanDown ^ 2) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F03AtanDown ^ 2)) = N3.frac (-14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F03AtanH0 = N3.frac (141448184328068771737050817387993117257067102260024643235740699837678213493141484896204681585953577114098436179721568526651) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c63498e75ee638b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F03AtanH1 = N3.frac (116623514783480368999279245983819492188869920395533321668607529681344498605969372165465642724990223) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9b10fbb625a54938
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-14805563897978013387969 : Int) * (116623514783480368999279245983819492188869920395533321668607529681344498605969372165465642724990223 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-575558966711200694024737072172535831066716345582649969945564772057405717784780808425812844454003614876238278779543609029 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F03AtanDown ^ 2)) * q11EdgeS004G007082F03AtanH1) = N3.frac (-575558966711200694024737072172535831066716345582649969945564772057405717784780808425812844454003614876238278779543609029) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-575558966711200694024737072172535831066716345582649969945564772057405717784780808425812844454003614876238278779543609029 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141448184328068771737050817387993117257067102260024643235740699837678213493141484896204681585953577114098436179721568526651 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082F03AtanDown ^ 2)) * q11EdgeS004G007082F03AtanH1)) = N3.frac (141448184328068771737050817387993117257067102260024643235740699837678213493141484896204681585953577114098436179721568526651) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141448184328068771737050817387993117257067102260024643235740699837678213493141484896204681585953577114098436179721568526651 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141448184328068771737050817387993117257067102260024643235740699837678213493141484896204681585953577114098436179721568526651 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082F03AtanDown ^ 2)) * q11EdgeS004G007082F03AtanH1)) = q11EdgeS004G007082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F03AtanDown ^ 2) 0 5 q11EdgeS004G007082F03AtanH1 q11EdgeS004G007082F03AtanH0 q11EdgeS004G007082F03AtanH1_exact hBridge33
theorem q11EdgeS004G007082F03AtanP0_exact : (q11EdgeS004G007082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G007082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G007082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f5686077a421bca3 : q11EdgeS004G007082F03AtanP1 = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G007082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F03AtanP1_exact : (q11EdgeS004G007082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G007082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G007082F03AtanP1 = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f5686077a421bca3
  have hBridge2 : q11EdgeS004G007082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082F03AtanDown = N3.frac (121678115937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121678115937 : Int) * (121678115937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14805563897978013387969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F03AtanDown ^ 2) = (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) := pow_two q11EdgeS004G007082F03AtanDown
  have hBridge10 : (q11EdgeS004G007082F03AtanDown ^ 2) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14805563897978013387969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14805563897978013387969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F03AtanP0 * (q11EdgeS004G007082F03AtanDown ^ 2)) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14805563897978013387969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14805563897978013387969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F03AtanP0 * (q11EdgeS004G007082F03AtanDown ^ 2)) = q11EdgeS004G007082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F03AtanDown ^ 2) 0 q11EdgeS004G007082F03AtanP0 q11EdgeS004G007082F03AtanP1 q11EdgeS004G007082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1e8a7666dbbbd4a0 : q11EdgeS004G007082F03AtanP2 = N3.frac (219204722337109906025349471297432601713944961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G007082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F03AtanP2_exact : (q11EdgeS004G007082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G007082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G007082F03AtanP2 = N3.frac (219204722337109906025349471297432601713944961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1e8a7666dbbbd4a0
  have hBridge2 : q11EdgeS004G007082F03AtanP1 = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f5686077a421bca3
  have hBridge3 : q11EdgeS004G007082F03AtanDown = N3.frac (121678115937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121678115937 : Int) * (121678115937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14805563897978013387969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F03AtanDown ^ 2) = (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) := pow_two q11EdgeS004G007082F03AtanDown
  have hBridge10 : (q11EdgeS004G007082F03AtanDown ^ 2) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14805563897978013387969 : Int) * (14805563897978013387969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (219204722337109906025349471297432601713944961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F03AtanP1 * (q11EdgeS004G007082F03AtanDown ^ 2)) = N3.frac (219204722337109906025349471297432601713944961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219204722337109906025349471297432601713944961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (219204722337109906025349471297432601713944961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F03AtanP1 * (q11EdgeS004G007082F03AtanDown ^ 2)) = q11EdgeS004G007082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F03AtanDown ^ 2) 1 q11EdgeS004G007082F03AtanP1 q11EdgeS004G007082F03AtanP2 q11EdgeS004G007082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d60d75ff8787fe60 : q11EdgeS004G007082F03AtanP3 = N3.frac (3245449523300609041121697689977069119947588816920362524500005574209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G007082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F03AtanP3_exact : (q11EdgeS004G007082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G007082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G007082F03AtanP3 = N3.frac (3245449523300609041121697689977069119947588816920362524500005574209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d60d75ff8787fe60
  have hBridge2 : q11EdgeS004G007082F03AtanP2 = N3.frac (219204722337109906025349471297432601713944961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1e8a7666dbbbd4a0
  have hBridge3 : q11EdgeS004G007082F03AtanDown = N3.frac (121678115937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121678115937 : Int) * (121678115937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14805563897978013387969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F03AtanDown ^ 2) = (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) := pow_two q11EdgeS004G007082F03AtanDown
  have hBridge10 : (q11EdgeS004G007082F03AtanDown ^ 2) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (219204722337109906025349471297432601713944961 : Int) * (14805563897978013387969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3245449523300609041121697689977069119947588816920362524500005574209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F03AtanP2 * (q11EdgeS004G007082F03AtanDown ^ 2)) = N3.frac (3245449523300609041121697689977069119947588816920362524500005574209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3245449523300609041121697689977069119947588816920362524500005574209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3245449523300609041121697689977069119947588816920362524500005574209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F03AtanP2 * (q11EdgeS004G007082F03AtanDown ^ 2)) = q11EdgeS004G007082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F03AtanDown ^ 2) 2 q11EdgeS004G007082F03AtanP2 q11EdgeS004G007082F03AtanP3 q11EdgeS004G007082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_57ba3e9a45c9d2c7 : q11EdgeS004G007082F03AtanP4 = N3.frac (48050710294889450581108800357621337317981057903917892695437880731257476951864529337291521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G007082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F03AtanP4_exact : (q11EdgeS004G007082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G007082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G007082F03AtanP4 = N3.frac (48050710294889450581108800357621337317981057903917892695437880731257476951864529337291521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57ba3e9a45c9d2c7
  have hBridge2 : q11EdgeS004G007082F03AtanP3 = N3.frac (3245449523300609041121697689977069119947588816920362524500005574209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d60d75ff8787fe60
  have hBridge3 : q11EdgeS004G007082F03AtanDown = N3.frac (121678115937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121678115937 : Int) * (121678115937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14805563897978013387969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F03AtanDown ^ 2) = (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) := pow_two q11EdgeS004G007082F03AtanDown
  have hBridge10 : (q11EdgeS004G007082F03AtanDown ^ 2) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3245449523300609041121697689977069119947588816920362524500005574209 : Int) * (14805563897978013387969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (48050710294889450581108800357621337317981057903917892695437880731257476951864529337291521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F03AtanP3 * (q11EdgeS004G007082F03AtanDown ^ 2)) = N3.frac (48050710294889450581108800357621337317981057903917892695437880731257476951864529337291521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48050710294889450581108800357621337317981057903917892695437880731257476951864529337291521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (48050710294889450581108800357621337317981057903917892695437880731257476951864529337291521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F03AtanP3 * (q11EdgeS004G007082F03AtanDown ^ 2)) = q11EdgeS004G007082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F03AtanDown ^ 2) 3 q11EdgeS004G007082F03AtanP3 q11EdgeS004G007082F03AtanP4 q11EdgeS004G007082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_16020e0422c5e981 : q11EdgeS004G007082F03AtanP5 = N3.frac (711417861614215711099651863432926374258317642752476473247472607474761859373793550622456638550499411787427110849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G007082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F03AtanP5_exact : (q11EdgeS004G007082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G007082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G007082F03AtanP5 = N3.frac (711417861614215711099651863432926374258317642752476473247472607474761859373793550622456638550499411787427110849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16020e0422c5e981
  have hBridge2 : q11EdgeS004G007082F03AtanP4 = N3.frac (48050710294889450581108800357621337317981057903917892695437880731257476951864529337291521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57ba3e9a45c9d2c7
  have hBridge3 : q11EdgeS004G007082F03AtanDown = N3.frac (121678115937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121678115937 : Int) * (121678115937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14805563897978013387969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F03AtanDown ^ 2) = (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) := pow_two q11EdgeS004G007082F03AtanDown
  have hBridge10 : (q11EdgeS004G007082F03AtanDown ^ 2) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48050710294889450581108800357621337317981057903917892695437880731257476951864529337291521 : Int) * (14805563897978013387969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (711417861614215711099651863432926374258317642752476473247472607474761859373793550622456638550499411787427110849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F03AtanP4 * (q11EdgeS004G007082F03AtanDown ^ 2)) = N3.frac (711417861614215711099651863432926374258317642752476473247472607474761859373793550622456638550499411787427110849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (711417861614215711099651863432926374258317642752476473247472607474761859373793550622456638550499411787427110849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (711417861614215711099651863432926374258317642752476473247472607474761859373793550622456638550499411787427110849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F03AtanP4 * (q11EdgeS004G007082F03AtanDown ^ 2)) = q11EdgeS004G007082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F03AtanDown ^ 2) 4 q11EdgeS004G007082F03AtanP4 q11EdgeS004G007082F03AtanP5 q11EdgeS004G007082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c12786b3b4dc8a66 : q11EdgeS004G007082F03AtanP6 = N3.frac (10532942608292150467326168101376668245310518269770721887021182097790511800420143140774911656387483228362236253924134661272071805975681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G007082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F03AtanP6_exact : (q11EdgeS004G007082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G007082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G007082F03AtanP6 = N3.frac (10532942608292150467326168101376668245310518269770721887021182097790511800420143140774911656387483228362236253924134661272071805975681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c12786b3b4dc8a66
  have hBridge2 : q11EdgeS004G007082F03AtanP5 = N3.frac (711417861614215711099651863432926374258317642752476473247472607474761859373793550622456638550499411787427110849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16020e0422c5e981
  have hBridge3 : q11EdgeS004G007082F03AtanDown = N3.frac (121678115937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121678115937 : Int) * (121678115937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14805563897978013387969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F03AtanDown ^ 2) = (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanDown) := pow_two q11EdgeS004G007082F03AtanDown
  have hBridge10 : (q11EdgeS004G007082F03AtanDown ^ 2) = N3.frac (14805563897978013387969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (711417861614215711099651863432926374258317642752476473247472607474761859373793550622456638550499411787427110849 : Int) * (14805563897978013387969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10532942608292150467326168101376668245310518269770721887021182097790511800420143140774911656387483228362236253924134661272071805975681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F03AtanP5 * (q11EdgeS004G007082F03AtanDown ^ 2)) = N3.frac (10532942608292150467326168101376668245310518269770721887021182097790511800420143140774911656387483228362236253924134661272071805975681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10532942608292150467326168101376668245310518269770721887021182097790511800420143140774911656387483228362236253924134661272071805975681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10532942608292150467326168101376668245310518269770721887021182097790511800420143140774911656387483228362236253924134661272071805975681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F03AtanP5 * (q11EdgeS004G007082F03AtanDown ^ 2)) = q11EdgeS004G007082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F03AtanDown ^ 2) 5 q11EdgeS004G007082F03AtanP5 q11EdgeS004G007082F03AtanP6 q11EdgeS004G007082F03AtanP5_exact hBridge19
def q11EdgeS004G007082F03AtanSeries : QI := ⟨((270491024616868498162197211922135550984837177540278274353359172725613418763937214875784669893969926711213914019980009274814829693850720752678793183128378666921 : Rat) / (715 * 2 ^ 520)), ((270491024619241527522976595708407732847528950203775086781210046137897202139265027373343712078419213526284464157353478885815767626357799026771331074155634233431 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS004G007082F03AtanShifted : QI := ⟨((270491024616868498162197211922135550984837177540278274353359172725613418763937214875784669893969926711213914019980009274814829693850720752678793183128378666921 : Rat) / (715 * 2 ^ 520)), ((270491024619241527522976595708407732847528950203775086781210046137897202139265027373343712078419213526284464157353478885815767626357799026771331074155634233431 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS004G007082F03AtanPositive : QI := ⟨((68368961325633253083754593982301800850259098343675706577731286761281797111114647419138276248875318358457357967637676327852706829809309665149930496939606584820167732823249989 : Rat) / (13637542724609375 * 2 ^ 520)), ((68368961325678515027057706195508199751783106528907006985211907889579411052204666949069405716358316195681166742491493688311516779476655671692782773638229270583049509166984123 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS004G007082F03AtanValue : QI := ⟨((802961908721 : Rat) / 549755813888), ((401480954361 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_de98d3c64ff381eb : q11EdgeS004G007082F03AtanSeries.lo = N3.frac (270491024616868498162197211922135550984837177540278274353359172725613418763937214875784669893969926711213914019980009274814829693850720752678793183128378666921) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2b2be16992505cd : q11EdgeS004G007082F03AtanSeries.hi = N3.frac (270491024619241527522976595708407732847528950203775086781210046137897202139265027373343712078419213526284464157353478885815767626357799026771331074155634233431) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F03AtanSeries_exact : atser q11EdgeS004G007082F03AtanRatio = q11EdgeS004G007082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G007082F03AtanRatio q11EdgeS004G007082F03AtanDown q11EdgeS004G007082F03AtanUp q11EdgeS004G007082F03AtanH0 q11EdgeS004G007082F03AtanP6 q11EdgeS004G007082F03AtanSeries
    q11EdgeS004G007082F03AtanDown_exact q11EdgeS004G007082F03AtanUp_exact q11EdgeS004G007082F03AtanH0_exact q11EdgeS004G007082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F03AtanDown = N3.frac (121678115937) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G007082F03AtanUp = N3.frac (60839057969) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G007082F03AtanH0 = N3.frac (141448184328068771737050817387993117257067102260024643235740699837678213493141484896204681585953577114098436179721568526651) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c63498e75ee638b0
  have hBridge7 : q11EdgeS004G007082F03AtanP6 = N3.frac (10532942608292150467326168101376668245310518269770721887021182097790511800420143140774911656387483228362236253924134661272071805975681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c12786b3b4dc8a66
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (121678115937 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121678115937 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G007082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (121678115937 : Int) * (141448184328068771737050817387993117257067102260024643235740699837678213493141484896204681585953577114098436179721568526651 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (17211148571748898450730058236596842033363446301383913260115519696918526742317507353544727657297828386789139394706556383565330652336987 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanH0) = N3.frac (17211148571748898450730058236596842033363446301383913260115519696918526742317507353544727657297828386789139394706556383565330652336987) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (121678115937 : Int) * (10532942608292150467326168101376668245310518269770721887021182097790511800420143140774911656387483228362236253924134661272071805975681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1281628611849539462130362212633261408059679598594718540177146810869742766390088782393345012546848890856303229537565428516663377107697882120528097 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanP6) = N3.frac (1281628611849539462130362212633261408059679598594718540177146810869742766390088782393345012546848890856303229537565428516663377107697882120528097) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1281628611849539462130362212633261408059679598594718540177146810869742766390088782393345012546848890856303229537565428516663377107697882120528097 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1281628611849539462130362212633261408059679598594718540177146810869742766390088782393345012546848890856303229537565428516663377107697882120528097 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanP6) / (13 : Rat)) = N3.frac (1281628611849539462130362212633261408059679598594718540177146810869742766390088782393345012546848890856303229537565428516663377107697882120528097) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((17211148571748898450730058236596842033363446301383913260115519696918526742317507353544727657297828386789139394706556383565330652336987 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1281628611849539462130362212633261408059679598594718540177146810869742766390088782393345012546848890856303229537565428516663377107697882120528097 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (270491024616868498162197211922135550984837177540278274353359172725613418763937214875784669893969926711213914019980009274814829693850720752678793183128378666921 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanH0) - ((q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanP6) / (13 : Rat))) = N3.frac (270491024616868498162197211922135550984837177540278274353359172725613418763937214875784669893969926711213914019980009274814829693850720752678793183128378666921) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((17211148571748898450730058236596842033363446301383913260115519696918526742317507353544727657297828386789139394706556383565330652336987 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1281628611849539462130362212633261408059679598594718540177146810869742766390088782393345012546848890856303229537565428516663377107697882120528097 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (270491024617009477309500661262969890828226836295164839109204591765032904913132886580087579660033194662594067397974202630063961890987553724160639950161636757591 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanH0) + ((q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanP6) / (13 : Rat))) = N3.frac (270491024617009477309500661262969890828226836295164839109204591765032904913132886580087579660033194662594067397974202630063961890987553724160639950161636757591) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60839057969 : Int) * 1099511627776 - (121678115937 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G007082F03AtanUp - q11EdgeS004G007082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((270491024617009477309500661262969890828226836295164839109204591765032904913132886580087579660033194662594067397974202630063961890987553724160639950161636757591 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (270491024619241527522976595708407732847528950203775086781210046137897202139265027373343712078419213526284464157353478885815767626357799026771331074155634233431 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanH0) + ((q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G007082F03AtanUp - q11EdgeS004G007082F03AtanDown)) = N3.frac (270491024619241527522976595708407732847528950203775086781210046137897202139265027373343712078419213526284464157353478885815767626357799026771331074155634233431) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G007082F03AtanSeries.lo = N3.frac (270491024616868498162197211922135550984837177540278274353359172725613418763937214875784669893969926711213914019980009274814829693850720752678793183128378666921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de98d3c64ff381eb
  have hBridge52 : q11EdgeS004G007082F03AtanSeries.hi = N3.frac (270491024619241527522976595708407732847528950203775086781210046137897202139265027373343712078419213526284464157353478885815767626357799026771331074155634233431) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2b2be16992505cd
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (270491024616868498162197211922135550984837177540278274353359172725613418763937214875784669893969926711213914019980009274814829693850720752678793183128378666921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (270491024616868498162197211922135550984837177540278274353359172725613418763937214875784669893969926711213914019980009274814829693850720752678793183128378666921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanH0) - ((q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanP6) / (13 : Rat))) = q11EdgeS004G007082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (270491024619241527522976595708407732847528950203775086781210046137897202139265027373343712078419213526284464157353478885815767626357799026771331074155634233431 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (270491024619241527522976595708407732847528950203775086781210046137897202139265027373343712078419213526284464157353478885815767626357799026771331074155634233431 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanH0) + ((q11EdgeS004G007082F03AtanDown * q11EdgeS004G007082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G007082F03AtanUp - q11EdgeS004G007082F03AtanDown)) = q11EdgeS004G007082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fbd7917d8bd2320d : q11EdgeS004G007082F03AtanShifted.lo = N3.frac (270491024616868498162197211922135550984837177540278274353359172725613418763937214875784669893969926711213914019980009274814829693850720752678793183128378666921) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd2e1425dcccfce3 : q11EdgeS004G007082F03AtanShifted.hi = N3.frac (270491024619241527522976595708407732847528950203775086781210046137897202139265027373343712078419213526284464157353478885815767626357799026771331074155634233431) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F03AtanShifted_exact : atanS q11EdgeS004G007082F03AtanReduced = q11EdgeS004G007082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G007082F03AtanReduced q11EdgeS004G007082F03AtanRatio q11EdgeS004G007082F03AtanIndex q11EdgeS004G007082F03AtanSeries q11EdgeS004G007082F03AtanShifted
    q11EdgeS004G007082F03AtanIndex_exact q11EdgeS004G007082F03AtanRatio_exact q11EdgeS004G007082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F03AtanSeries.lo = N3.frac (270491024616868498162197211922135550984837177540278274353359172725613418763937214875784669893969926711213914019980009274814829693850720752678793183128378666921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de98d3c64ff381eb
  have hBridge5 : q11EdgeS004G007082F03AtanSeries.hi = N3.frac (270491024619241527522976595708407732847528950203775086781210046137897202139265027373343712078419213526284464157353478885815767626357799026771331074155634233431) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2b2be16992505cd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (270491024616868498162197211922135550984837177540278274353359172725613418763937214875784669893969926711213914019980009274814829693850720752678793183128378666921 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (270491024616868498162197211922135550984837177540278274353359172725613418763937214875784669893969926711213914019980009274814829693850720752678793183128378666921 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G007082F03AtanSeries.lo) = N3.frac (270491024616868498162197211922135550984837177540278274353359172725613418763937214875784669893969926711213914019980009274814829693850720752678793183128378666921) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (270491024619241527522976595708407732847528950203775086781210046137897202139265027373343712078419213526284464157353478885815767626357799026771331074155634233431 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (270491024619241527522976595708407732847528950203775086781210046137897202139265027373343712078419213526284464157353478885815767626357799026771331074155634233431 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G007082F03AtanSeries.hi) = N3.frac (270491024619241527522976595708407732847528950203775086781210046137897202139265027373343712078419213526284464157353478885815767626357799026771331074155634233431) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G007082F03AtanShifted.lo = N3.frac (270491024616868498162197211922135550984837177540278274353359172725613418763937214875784669893969926711213914019980009274814829693850720752678793183128378666921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbd7917d8bd2320d
  have hBridge17 : q11EdgeS004G007082F03AtanShifted.hi = N3.frac (270491024619241527522976595708407732847528950203775086781210046137897202139265027373343712078419213526284464157353478885815767626357799026771331074155634233431) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd2e1425dcccfce3
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (270491024616868498162197211922135550984837177540278274353359172725613418763937214875784669893969926711213914019980009274814829693850720752678793183128378666921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (270491024616868498162197211922135550984837177540278274353359172725613418763937214875784669893969926711213914019980009274814829693850720752678793183128378666921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G007082F03AtanSeries.lo) = q11EdgeS004G007082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (270491024619241527522976595708407732847528950203775086781210046137897202139265027373343712078419213526284464157353478885815767626357799026771331074155634233431 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (270491024619241527522976595708407732847528950203775086781210046137897202139265027373343712078419213526284464157353478885815767626357799026771331074155634233431 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G007082F03AtanSeries.hi) = q11EdgeS004G007082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G007082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7c2de82fae50e493 : q11EdgeS004G007082F03AtanPositive.lo = N3.frac (68368961325633253083754593982301800850259098343675706577731286761281797111114647419138276248875318358457357967637676327852706829809309665149930496939606584820167732823249989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24b030a392987122 : q11EdgeS004G007082F03AtanPositive.hi = N3.frac (68368961325678515027057706195508199751783106528907006985211907889579411052204666949069405716358316195681166742491493688311516779476655671692782773638229270583049509166984123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F03AtanPositive_exact : atanP q11EdgeS004G007082F03AtanMagnitude = q11EdgeS004G007082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G007082F03AtanMagnitude q11EdgeS004G007082F03AtanReduced q11EdgeS004G007082F03AtanShifted q11EdgeS004G007082F03AtanPositive
    q11EdgeS004G007082F03AtanReduced_exact q11EdgeS004G007082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F03AtanMagnitude = N3.frac (1241576205041797591341) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (1 : Int) * 137399777870000000000 < (1241576205041797591341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1104176427171797591340 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G007082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G007082F03AtanShifted.lo = N3.frac (270491024616868498162197211922135550984837177540278274353359172725613418763937214875784669893969926711213914019980009274814829693850720752678793183128378666921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbd7917d8bd2320d
  have hBridge24 : q11EdgeS004G007082F03AtanShifted.hi = N3.frac (270491024619241527522976595708407732847528950203775086781210046137897202139265027373343712078419213526284464157353478885815767626357799026771331074155634233431) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd2e1425dcccfce3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (270491024619241527522976595708407732847528950203775086781210046137897202139265027373343712078419213526284464157353478885815767626357799026771331074155634233431 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (68368961325633253083754593982301800850259098343675706577731286761281797111114647419138276248875318358457357967637676327852706829809309665149930496939606584820167732823249989 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082F03AtanShifted.hi) = N3.frac (68368961325633253083754593982301800850259098343675706577731286761281797111114647419138276248875318358457357967637676327852706829809309665149930496939606584820167732823249989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (270491024616868498162197211922135550984837177540278274353359172725613418763937214875784669893969926711213914019980009274814829693850720752678793183128378666921 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (68368961325678515027057706195508199751783106528907006985211907889579411052204666949069405716358316195681166742491493688311516779476655671692782773638229270583049509166984123 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082F03AtanShifted.lo) = N3.frac (68368961325678515027057706195508199751783106528907006985211907889579411052204666949069405716358316195681166742491493688311516779476655671692782773638229270583049509166984123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G007082F03AtanPositive.lo = N3.frac (68368961325633253083754593982301800850259098343675706577731286761281797111114647419138276248875318358457357967637676327852706829809309665149930496939606584820167732823249989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c2de82fae50e493
  have hBridge46 : q11EdgeS004G007082F03AtanPositive.hi = N3.frac (68368961325678515027057706195508199751783106528907006985211907889579411052204666949069405716358316195681166742491493688311516779476655671692782773638229270583049509166984123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24b030a392987122
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (68368961325633253083754593982301800850259098343675706577731286761281797111114647419138276248875318358457357967637676327852706829809309665149930496939606584820167732823249989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (68368961325633253083754593982301800850259098343675706577731286761281797111114647419138276248875318358457357967637676327852706829809309665149930496939606584820167732823249989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082F03AtanShifted.hi) = q11EdgeS004G007082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (68368961325678515027057706195508199751783106528907006985211907889579411052204666949069405716358316195681166742491493688311516779476655671692782773638229270583049509166984123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (68368961325678515027057706195508199751783106528907006985211907889579411052204666949069405716358316195681166742491493688311516779476655671692782773638229270583049509166984123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082F03AtanShifted.lo) = q11EdgeS004G007082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G007082F03AtanValue_exact : atanI q11EdgeS004G007082F03AtanArgument = q11EdgeS004G007082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G007082F03AtanArgument q11EdgeS004G007082F03AtanMagnitude q11EdgeS004G007082F03AtanPositive q11EdgeS004G007082F03AtanValue
    q11EdgeS004G007082F03AtanMagnitude_exact q11EdgeS004G007082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F03AtanArgument = N3.frac (1241576205041797591341) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (0 : Int) * 137399777870000000000 ≤ (1241576205041797591341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1241576205041797591341 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G007082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082F03AtanPositive.lo = N3.frac (68368961325633253083754593982301800850259098343675706577731286761281797111114647419138276248875318358457357967637676327852706829809309665149930496939606584820167732823249989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c2de82fae50e493
  have hBridge10 : q11EdgeS004G007082F03AtanPositive.hi = N3.frac (68368961325678515027057706195508199751783106528907006985211907889579411052204666949069405716358316195681166742491493688311516779476655671692782773638229270583049509166984123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24b030a392987122
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1605923817442 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (68368961325633253083754593982301800850259098343675706577731286761281797111114647419138276248875318358457357967637676327852706829809309665149930496939606584820167732823249989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38944587893909020268613643321931430998826448722567210073734960203806571178542987660058340023303121060684699840536719344046041272449504237579772634115290549843059503964094464 rfl
  have hInt13 : (68368961325633253083754593982301800850259098343675706577731286761281797111114647419138276248875318358457357967637676327852706829809309665149930496939606584820167732823249989 : Int) * 1099511627776 < ((1605923817442 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7864897799005808472574969342703236877871532535848616415876106359968142110043858474772422296957308386572979742487389671385765496156656883082825310412786250156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS004G007082F03AtanPositive.lo) = N3.frac (1605923817442) 1099511627776 := root129_rdn_cert (1605923817442 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1605923817444 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (68368961325678515027057706195508199751783106528907006985211907889579411052204666949069405716358316195681166742491493688311516779476655671692782773638229270583049509166984123 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41901135158504123236778651131137330009743301558421207534171133784749802992162655491658591313280162475500042702986476287182471871587996167727359289974296018188546876477800447 rfl
  have hInt17 : (68368961325678515027057706195508199751783106528907006985211907889579411052204666949069405716358316195681166742491493688311516779476655671692782773638229270583049509166984123 : Int) * 1099511627776 ≤ (1605923817444 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4908350534410705504409961533497337866954679699994618955439932779024910296424190643172171006980266971757636880037632728249334897018164952935238654553780781811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS004G007082F03AtanPositive.hi) = N3.frac (1605923817444) 1099511627776 := root129_rup_cert (1605923817444 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G007082F03AtanValue.lo = N3.frac (802961908721) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G007082F03AtanValue.hi = N3.frac (401480954361) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1605923817442 : Int) * 549755813888 = (802961908721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G007082F03AtanPositive.lo) = q11EdgeS004G007082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1605923817444 : Int) * 274877906944 = (401480954361 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G007082F03AtanPositive.hi) = q11EdgeS004G007082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G007082F03 : EV := ⟨⟨((355122786415 : Rat) / 68719476736), ((710245572831 : Rat) / 137438953472)⟩, ⟨((3838897422597 : Rat) / 2199023255552), ((3838897422599 : Rat) / 2199023255552)⟩, ⟨((802961908721 : Rat) / 549755813888), ((401480954361 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G007082F03AtU_exact : edge q11EdgeS004G007082F03U q11EdgeS004G007082Y = q11EdgeS004G007082F03 := by
  refine q11Edge082_exact q11EdgeS004G007082F03U q11EdgeS004G007082Y q11EdgeS004G007082F03LogArgument q11EdgeS004G007082F03AtanArgument q11EdgeS004G007082F03LogValue q11EdgeS004G007082F03AtanValue q11EdgeS004G007082F03
    q11EdgeS004G007082F03LogArgument_exact q11EdgeS004G007082F03AtanArgument_exact q11EdgeS004G007082F03LogValue_exact q11EdgeS004G007082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F03U = N3.frac (1241576205041797591341) (217999941800047045000) := rfl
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
  have hInt18 : (0 : Int) * 217999941800047045000 ≤ (1241576205041797591341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1241576205041797591341 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G007082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43599988360009409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43599988360009408 rfl
  have hInt22 : (0 : Int) * 43599988360009409 ≤ (27479955574000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27479955574000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G007082F03LogValue.lo = N3.frac (3838897422597) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G007082F03LogValue.hi = N3.frac (3838897422599) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3838897422597 : Int) * (2199023255552 : Int) = (3838897422597 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F03LogValue.lo) = N3.frac (3838897422597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3838897422599 : Int) * (2199023255552 : Int) = (3838897422599 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F03LogValue.hi) = N3.frac (3838897422599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G007082F03AtanValue.lo = N3.frac (802961908721) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G007082F03AtanValue.hi = N3.frac (401480954361) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3838897422597 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1639874167045 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F03LogValue.lo) - (1 : Rat)) = N3.frac (1639874167045) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (95877388345457195984531488768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1241576205041797591341 : Int) * (1639874167045 : Int) * (95877388345457195984531488768000 : Int) = (407205749013161990901961935911469 : Int) * 217999941800047045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F03LogValue.lo) - (1 : Rat))) = N3.frac (407205749013161990901961935911469) (95877388345457195984531488768000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (187260524112221085907288064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27479955574000000 : Int) * (802961908721 : Int) * (187260524112221085907288064 : Int) = (172385606088025962194171875 : Int) * 43599988360009409 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G007082Y * q11EdgeS004G007082F03AtanValue.lo) = N3.frac (172385606088025962194171875) (187260524112221085907288064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (95877388345457195984531488768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (187260524112221085907288064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (95877388345457195984531488768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((407205749013161990901961935911469 : Int) * 187260524112221085907288064 + (172385606088025962194171875 : Int) * 95877388345457195984531488768000) * (95877388345457195984531488768000 : Int) = (495467179330231283545377935911469 : Int) * 95877388345457195984531488768000 * 187260524112221085907288064 := rfl
  have hBridge57 : ((q11EdgeS004G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F03AtanValue.lo)) = N3.frac (495467179330231283545377935911469) (95877388345457195984531488768000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3838897422599 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1639874167047 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F03LogValue.hi) - (1 : Rat)) = N3.frac (1639874167047) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1241576205041797591341 : Int) * (1639874167047 : Int) * (479386941727285979922657443840000 : Int) = (2036028745068293106919893274740027 : Int) * 217999941800047045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F03LogValue.hi) - (1 : Rat))) = N3.frac (2036028745068293106919893274740027) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (93630262056110542953644032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27479955574000000 : Int) * (401480954361 : Int) * (93630262056110542953644032 : Int) = (86192803044120324673546875 : Int) * 43599988360009409 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G007082Y * q11EdgeS004G007082F03AtanValue.hi) = N3.frac (86192803044120324673546875) (93630262056110542953644032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (93630262056110542953644032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2036028745068293106919893274740027 : Int) * 93630262056110542953644032 + (86192803044120324673546875 : Int) * 479386941727285979922657443840000) * (479386941727285979922657443840000 : Int) = (2477335896654189169248453274740027 : Int) * 479386941727285979922657443840000 * 93630262056110542953644032 := rfl
  have hBridge77 : ((q11EdgeS004G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F03AtanValue.hi)) = N3.frac (2477335896654189169248453274740027) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (95877388345457195984531488768000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5681964582640 : Int) * 95877388345457195984531488768000 ≤ (495467179330231283545377935911469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57003295303154201527318629842944 rfl
  have hInt80 : (495467179330231283545377935911469 : Int) * 1099511627776 < ((5681964582640 : Int)+1) * 95877388345457195984531488768000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38874093042302994457212858925055 rfl
  have hBridge81 : (rdn ((q11EdgeS004G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F03AtanValue.lo))) = N3.frac (5681964582640) 1099511627776 := root129_rdn_cert (5681964582640 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (479386941727285979922657443840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5681964582648 : Int)-1) * 479386941727285979922657443840000 < (2477335896654189169248453274740027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263853446539298452191388947709951 rfl
  have hInt84 : (2477335896654189169248453274740027 : Int) * 1099511627776 ≤ (5681964582648 : Int) * 479386941727285979922657443840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215533495187987527731268496130048 rfl
  have hBridge85 : (rup ((q11EdgeS004G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F03AtanValue.hi))) = N3.frac (5681964582648) 1099511627776 := root129_rup_cert (5681964582648 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G007082F03.g.lo = N3.frac (355122786415) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5681964582640 : Int) * 68719476736 = (355122786415 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F03AtanValue.lo))) = q11EdgeS004G007082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G007082F03.g.hi = N3.frac (710245572831) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5681964582648 : Int) * 137438953472 = (710245572831 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F03AtanValue.hi))) = q11EdgeS004G007082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G007082F03.l.lo = N3.frac (3838897422597) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3838897422597 : Int) * 2199023255552 = (3838897422597 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F03LogValue.lo) = q11EdgeS004G007082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G007082F03.l.hi = N3.frac (3838897422599) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3838897422599 : Int) * 2199023255552 = (3838897422599 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F03LogValue.hi) = q11EdgeS004G007082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G007082F03.a.lo = N3.frac (802961908721) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (802961908721 : Int) * 549755813888 = (802961908721 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G007082F03AtanValue.lo = q11EdgeS004G007082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G007082F03.a.hi = N3.frac (401480954361) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (401480954361 : Int) * 274877906944 = (401480954361 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G007082F03AtanValue.hi = q11EdgeS004G007082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G007082F03_exact : edge (q11EdgeS004G007082X + frequencyEdge 3) q11EdgeS004G007082Y = q11EdgeS004G007082F03 := by
  rw [q11EdgeS004G007082F03U_exact]
  exact q11EdgeS004G007082F03AtU_exact

end Li2Lean.P0.Q11Data
end
