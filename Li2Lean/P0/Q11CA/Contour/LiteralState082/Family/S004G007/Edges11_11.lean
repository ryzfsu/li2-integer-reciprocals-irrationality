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
def q11EdgeS004G007082F02U : Rat := ((1023576263241750546341 : Rat) / 217999941800047045000)
def q11EdgeS004G007082F02LogArgument : Rat := ((1066587065630670752399201534022171988488281 : Rat) / 47523974624823898854523964213232025000000)
def q11EdgeS004G007082F02AtanArgument : Rat := ((1023576263241750546341 : Rat) / 137399777870000000000)
theorem q11EdgeS004G007082F02U_exact : q11EdgeS004G007082X + frequencyEdge 2 = q11EdgeS004G007082F02U := by
  have hBridge1 : q11EdgeS004G007082X = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478576408741632933841 : Int) * 2 + (5 : Int) * 217999941800047045000) * (217999941800047045000 : Int) = (1023576263241750546341 : Int) * 217999941800047045000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G007082X + frequencyEdge 2) = N3.frac (1023576263241750546341) (217999941800047045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G007082F02U = N3.frac (1023576263241750546341) (217999941800047045000) := rfl
  have hInt9 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1023576263241750546341 : Int) * 217999941800047045000 = (1023576263241750546341 : Int) * 217999941800047045000 := rfl
  have hBridge12 : (q11EdgeS004G007082X + frequencyEdge 2) = q11EdgeS004G007082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G007082F02LogArgument_exact : q11EdgeS004G007082F02U ^ 2 + q11EdgeS004G007082Y ^ 2 = q11EdgeS004G007082F02LogArgument := by
  have hBridge1 : q11EdgeS004G007082F02U = N3.frac (1023576263241750546341) (217999941800047045000) := rfl
  have hInt2 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1023576263241750546341 : Int) * (1023576263241750546341 : Int) * (47523974624823898854523964213232025000000 : Int) = (1047708366671945410662301534022171988488281 : Int) * 217999941800047045000 * 217999941800047045000 := rfl
  have hBridge6 : (q11EdgeS004G007082F02U * q11EdgeS004G007082F02U) = N3.frac (1047708366671945410662301534022171988488281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F02U ^ 2) = (q11EdgeS004G007082F02U * q11EdgeS004G007082F02U) := pow_two q11EdgeS004G007082F02U
  have hBridge8 : (q11EdgeS004G007082F02U ^ 2) = N3.frac (1047708366671945410662301534022171988488281) (47523974624823898854523964213232025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1047708366671945410662301534022171988488281 : Int) * 1900958984992955954180958568529281 + (755147958349013669476000000000000 : Int) * 47523974624823898854523964213232025000000) * (47523974624823898854523964213232025000000 : Int) = (1066587065630670752399201534022171988488281 : Int) * 47523974624823898854523964213232025000000 * 1900958984992955954180958568529281 := rfl
  have hBridge21 : ((q11EdgeS004G007082F02U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = N3.frac (1066587065630670752399201534022171988488281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G007082F02LogArgument = N3.frac (1066587065630670752399201534022171988488281) (47523974624823898854523964213232025000000) := rfl
  have hInt23 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1066587065630670752399201534022171988488281 : Int) * 47523974624823898854523964213232025000000 = (1066587065630670752399201534022171988488281 : Int) * 47523974624823898854523964213232025000000 := rfl
  have hBridge26 : ((q11EdgeS004G007082F02U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = q11EdgeS004G007082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G007082F02AtanArgument_exact : q11EdgeS004G007082F02U / q11EdgeS004G007082Y = q11EdgeS004G007082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G007082F02U = N3.frac (1023576263241750546341) (217999941800047045000) := rfl
  have hBridge2 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27479955574000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1023576263241750546341 : Int) * 43599988360009409 * (137399777870000000000 : Int) = (1023576263241750546341 : Int) * 217999941800047045000 * (27479955574000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G007082F02U / q11EdgeS004G007082Y) = N3.frac (1023576263241750546341) (137399777870000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G007082F02AtanArgument = N3.frac (1023576263241750546341) (137399777870000000000) := rfl
  have hInt10 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1023576263241750546341 : Int) * 137399777870000000000 = (1023576263241750546341 : Int) * 137399777870000000000 := rfl
  have hBridge13 : (q11EdgeS004G007082F02U / q11EdgeS004G007082Y) = q11EdgeS004G007082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G007082F02LogK : Int := 5
def q11EdgeS004G007082F02LogDown : Rat := ((771140309939 : Rat) / 1099511627776)
def q11EdgeS004G007082F02LogUp : Rat := ((192785077485 : Rat) / 274877906944)
def q11EdgeS004G007082F02LogY : Rat := ((-328371317837 : Rat) / 1870651937715)
theorem q11EdgeS004G007082F02LogK_exact : logRed q11EdgeS004G007082F02LogArgument = q11EdgeS004G007082F02LogK := by
  have hBridge1 : q11EdgeS004G007082F02LogArgument = N3.frac (1066587065630670752399201534022171988488281) (47523974624823898854523964213232025000000) := rfl
  have hInt2 : (47523974624823898854523964213232025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (20752779435047499060519096955962172078121 : Int) * 1066587065630670752399201534022171988488281 + (-465757468647117846216301821984252037737081 : Int) * 47523974624823898854523964213232025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G007082F02LogArgument.num = (1066587065630670752399201534022171988488281 : Int) ∧ q11EdgeS004G007082F02LogArgument.den = (47523974624823898854523964213232025000000 : Nat) := N3.canonical hInt2 (20752779435047499060519096955962172078121) (-465757468647117846216301821984252037737081) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1066587065630670752399201534022171988488281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1066587065630670752399201534022171988488281 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1066587065630670752399201534022171988488281 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 47523974624823898854523964213232025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (47523974624823898854523964213232025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 47523974624823898854523964213232025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (760383593997182381672383427411712400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1066587065630670752399201534022171988488281 : Int) * 1 * (760383593997182381672383427411712400000000 : Int) = (1066587065630670752399201534022171988488281 : Int) * 47523974624823898854523964213232025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G007082F02LogArgument / pow2z (4 : Int)) = N3.frac (1066587065630670752399201534022171988488281) (760383593997182381672383427411712400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (760383593997182381672383427411712400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 760383593997182381672383427411712399999999 rfl
  have hInt41 : (4 : Int) * 760383593997182381672383427411712400000000 < (1066587065630670752399201534022171988488281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158226820903282730508070892419666365464842 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G007082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (139 : Int) - 135 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G007082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G007082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1066587065630670752399201534022171988488281 : Int) - (Nat.log2 47523974624823898854523964213232025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G007082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G007082F02LogDown_exact : rdn (q11EdgeS004G007082F02LogArgument / pow2z q11EdgeS004G007082F02LogK) = q11EdgeS004G007082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G007082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G007082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F02LogArgument = N3.frac (1066587065630670752399201534022171988488281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1520767187994364763344766854823424800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1066587065630670752399201534022171988488281 : Int) * 1 * (1520767187994364763344766854823424800000000 : Int) = (1066587065630670752399201534022171988488281 : Int) * 47523974624823898854523964213232025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F02LogArgument / pow2z q11EdgeS004G007082F02LogK) = N3.frac (1066587065630670752399201534022171988488281) (1520767187994364763344766854823424800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1520767187994364763344766854823424800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (771140309939 : Int) * 1520767187994364763344766854823424800000000 ≤ (1066587065630670752399201534022171988488281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1370219610056837293164550148321488610093056 rfl
  have hInt18 : (1066587065630670752399201534022171988488281 : Int) * 1099511627776 < ((771140309939 : Int)+1) * 1520767187994364763344766854823424800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150547577937527470180216706501936189906943 rfl
  have hBridge19 : (rdn (q11EdgeS004G007082F02LogArgument / pow2z q11EdgeS004G007082F02LogK)) = N3.frac (771140309939) 1099511627776 := root129_rdn_cert (771140309939 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082F02LogDown = N3.frac (771140309939) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (771140309939 : Int) * 1099511627776 = (771140309939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G007082F02LogArgument / pow2z q11EdgeS004G007082F02LogK)) = q11EdgeS004G007082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082F02LogUp_exact : rup (q11EdgeS004G007082F02LogArgument / pow2z q11EdgeS004G007082F02LogK) = q11EdgeS004G007082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G007082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G007082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F02LogArgument = N3.frac (1066587065630670752399201534022171988488281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1520767187994364763344766854823424800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1066587065630670752399201534022171988488281 : Int) * 1 * (1520767187994364763344766854823424800000000 : Int) = (1066587065630670752399201534022171988488281 : Int) * 47523974624823898854523964213232025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F02LogArgument / pow2z q11EdgeS004G007082F02LogK) = N3.frac (1066587065630670752399201534022171988488281) (1520767187994364763344766854823424800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1520767187994364763344766854823424800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((771140309940 : Int)-1) * 1520767187994364763344766854823424800000000 < (1066587065630670752399201534022171988488281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1370219610056837293164550148321488610093055 rfl
  have hInt18 : (1066587065630670752399201534022171988488281 : Int) * 1099511627776 ≤ (771140309940 : Int) * 1520767187994364763344766854823424800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150547577937527470180216706501936189906944 rfl
  have hBridge19 : (rup (q11EdgeS004G007082F02LogArgument / pow2z q11EdgeS004G007082F02LogK)) = N3.frac (771140309940) 1099511627776 := root129_rup_cert (771140309940 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082F02LogUp = N3.frac (192785077485) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (771140309940 : Int) * 274877906944 = (192785077485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G007082F02LogArgument / pow2z q11EdgeS004G007082F02LogK)) = q11EdgeS004G007082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082F02LogY_exact : logCoordinate q11EdgeS004G007082F02LogDown = q11EdgeS004G007082F02LogY := by
  have hBridge1 : q11EdgeS004G007082F02LogDown = N3.frac (771140309939) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((771140309939 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-328371317837 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G007082F02LogDown - (1 : Rat)) = N3.frac (-328371317837) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((771140309939 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1870651937715 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G007082F02LogDown + (1 : Rat)) = N3.frac (1870651937715) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-328371317837 : Int) * 1099511627776 * (1870651937715 : Int) = (-328371317837 : Int) * 1099511627776 * (1870651937715 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G007082F02LogDown - (1 : Rat)) / (q11EdgeS004G007082F02LogDown + (1 : Rat))) = N3.frac (-328371317837) (1870651937715) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G007082F02LogDown = ((q11EdgeS004G007082F02LogDown - (1 : Rat)) / (q11EdgeS004G007082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G007082F02LogDown = N3.frac (-328371317837) (1870651937715) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G007082F02LogY = N3.frac (-328371317837) (1870651937715) := rfl
  have hInt23 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-328371317837 : Int) * 1870651937715 = (-328371317837 : Int) * 1870651937715 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G007082F02LogDown = q11EdgeS004G007082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G007082F02LogH0 : Rat := ((13608830684436759526459861748034548514677747074727703948020484790430510382409716302487978673421970968404546435657331464095956 : Rat) / 13467883528408371208085905078071182323669061537884375000422419416278504426060926123933220516596436932550811635284056552734375)
def q11EdgeS004G007082F02LogH1 : Rat := ((1307151379255462177031356514567230308118884218707928900727460480350294920034715873175233149109909349 : Rat) / 3848693936335999004450070342598765722219985591875012698473110536042311550409458322653788707718359375)
def q11EdgeS004G007082F02LogH2 : Rat := ((224927318707256929711452819180578331196954053988724343535329223296930574496 : Rat) / 1099834653629501298414667905954989940284406439805635374118957483342602984375)
def q11EdgeS004G007082F02LogH3 : Rat := ((46002900478294461268598958799927975507878953514509 : Rat) / 314297859308582163592883696840109693040289832849375)
def q11EdgeS004G007082F02LogH4 : Rat := ((1461599070157325900105948 : Rat) / 12830908464281908877877825)
def q11EdgeS004G007082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082F02LogP1 : Rat := ((107827722378008074358569 : Rat) / 3499338672076884239421225)
def q11EdgeS004G007082F02LogP2 : Rat := ((11626817713228783254272317179909430300783727761 : Rat) / 12245371141892811568553910266497780248322980500625)
def q11EdgeS004G007082F02LogP3 : Rat := ((1253693272521739937835643809096760507047129920456232576997662793534009 : Rat) / 42850700790759790847324723608635971699392458693726053537102239610750765625)
def q11EdgeS004G007082F02LogP4 : Rat := ((135182890136650592755474662403285775650936049853002086190663584525942593984223345803362073121 : Rat) / 149949114402701259913639104257094768398181256826299196044406904001648501964004869713783975625390625)
def q11EdgeS004G007082F02LogP5 : Rat := ((14576463147911526113553816987529346988047562972017859606668702166442683223977521143617755601128721228482114150923849 : Rat) / 524722734873053423691658639405370739883210189787702922094379977257604068547828290542852747399861179190291362413664541015625)
def q11EdgeS004G007082F02LogP6 : Rat := ((1571746821566269683868702333238863555684059019755206264306315774136684938929327868130177292954071604771523032440645188956450670139439612081 : Rat) / 1836182558259221764623961888777896588103546432860883159558445411196642277221447820406194379172898773828918915432898302402984999319966461523681640625)
theorem q11EdgeS004G007082F02LogH6_exact : hsum (q11EdgeS004G007082F02LogY ^ 2) 6 0 = q11EdgeS004G007082F02LogH6 := by
  have hBridge1 : q11EdgeS004G007082F02LogY = N3.frac (-328371317837) (1870651937715) := rfl
  have hInt2 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328371317837 : Int) * (-328371317837 : Int) * (3499338672076884239421225 : Int) = (107827722378008074358569 : Int) * 1870651937715 * 1870651937715 := rfl
  have hBridge6 : (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) = N3.frac (107827722378008074358569) (3499338672076884239421225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F02LogY ^ 2) = (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) := pow_two q11EdgeS004G007082F02LogY
  have hBridge8 : (q11EdgeS004G007082F02LogY ^ 2) = N3.frac (107827722378008074358569) (3499338672076884239421225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G007082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G007082F02LogH5_exact : hsum (q11EdgeS004G007082F02LogY ^ 2) 5 1 = q11EdgeS004G007082F02LogH5 := by
  have hBridge1 : q11EdgeS004G007082F02LogY = N3.frac (-328371317837) (1870651937715) := rfl
  have hInt2 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328371317837 : Int) * (-328371317837 : Int) * (3499338672076884239421225 : Int) = (107827722378008074358569 : Int) * 1870651937715 * 1870651937715 := rfl
  have hBridge6 : (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) = N3.frac (107827722378008074358569) (3499338672076884239421225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F02LogY ^ 2) = (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) := pow_two q11EdgeS004G007082F02LogY
  have hBridge8 : (q11EdgeS004G007082F02LogY ^ 2) = N3.frac (107827722378008074358569) (3499338672076884239421225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107827722378008074358569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3499338672076884239421225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G007082F02LogY ^ 2) * q11EdgeS004G007082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082F02LogY ^ 2) * q11EdgeS004G007082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082F02LogY ^ 2) * q11EdgeS004G007082F02LogH6)) = q11EdgeS004G007082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F02LogY ^ 2) 5 0 q11EdgeS004G007082F02LogH6 q11EdgeS004G007082F02LogH5 q11EdgeS004G007082F02LogH6_exact hBridge32
theorem q11EdgeS004G007082F02LogH4_exact : hsum (q11EdgeS004G007082F02LogY ^ 2) 4 2 = q11EdgeS004G007082F02LogH4 := by
  have hBridge1 : q11EdgeS004G007082F02LogY = N3.frac (-328371317837) (1870651937715) := rfl
  have hInt2 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328371317837 : Int) * (-328371317837 : Int) * (3499338672076884239421225 : Int) = (107827722378008074358569 : Int) * 1870651937715 * 1870651937715 := rfl
  have hBridge6 : (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) = N3.frac (107827722378008074358569) (3499338672076884239421225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F02LogY ^ 2) = (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) := pow_two q11EdgeS004G007082F02LogY
  have hBridge8 : (q11EdgeS004G007082F02LogY ^ 2) = N3.frac (107827722378008074358569) (3499338672076884239421225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F02LogH4 = N3.frac (1461599070157325900105948) (12830908464281908877877825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38492725392845726633633475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107827722378008074358569 : Int) * (1 : Int) * (38492725392845726633633475 : Int) = (107827722378008074358569 : Int) * 3499338672076884239421225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G007082F02LogY ^ 2) * q11EdgeS004G007082F02LogH5) = N3.frac (107827722378008074358569) (38492725392845726633633475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38492725392845726633633475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12830908464281908877877825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38492725392845726633633475 + (107827722378008074358569 : Int) * 9) * (12830908464281908877877825 : Int) = (1461599070157325900105948 : Int) * 9 * 38492725392845726633633475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082F02LogY ^ 2) * q11EdgeS004G007082F02LogH5)) = N3.frac (1461599070157325900105948) (12830908464281908877877825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12830908464281908877877825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12830908464281908877877825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1461599070157325900105948 : Int) * 12830908464281908877877825 = (1461599070157325900105948 : Int) * 12830908464281908877877825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082F02LogY ^ 2) * q11EdgeS004G007082F02LogH5)) = q11EdgeS004G007082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F02LogY ^ 2) 4 1 q11EdgeS004G007082F02LogH5 q11EdgeS004G007082F02LogH4 q11EdgeS004G007082F02LogH5_exact hBridge32
theorem q11EdgeS004G007082F02LogH3_exact : hsum (q11EdgeS004G007082F02LogY ^ 2) 3 3 = q11EdgeS004G007082F02LogH3 := by
  have hBridge1 : q11EdgeS004G007082F02LogY = N3.frac (-328371317837) (1870651937715) := rfl
  have hInt2 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328371317837 : Int) * (-328371317837 : Int) * (3499338672076884239421225 : Int) = (107827722378008074358569 : Int) * 1870651937715 * 1870651937715 := rfl
  have hBridge6 : (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) = N3.frac (107827722378008074358569) (3499338672076884239421225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F02LogY ^ 2) = (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) := pow_two q11EdgeS004G007082F02LogY
  have hBridge8 : (q11EdgeS004G007082F02LogY ^ 2) = N3.frac (107827722378008074358569) (3499338672076884239421225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F02LogH3 = N3.frac (46002900478294461268598958799927975507878953514509) (314297859308582163592883696840109693040289832849375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F02LogH4 = N3.frac (1461599070157325900105948) (12830908464281908877877825) := rfl
  have hInt19 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12830908464281908877877825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44899694186940309084697670977158527577184261835625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107827722378008074358569 : Int) * (1461599070157325900105948 : Int) * (44899694186940309084697670977158527577184261835625 : Int) = (157600898764878883414469688967063990099241668412 : Int) * 3499338672076884239421225 * 12830908464281908877877825 := rfl
  have hBridge23 : ((q11EdgeS004G007082F02LogY ^ 2) * q11EdgeS004G007082F02LogH4) = N3.frac (157600898764878883414469688967063990099241668412) (44899694186940309084697670977158527577184261835625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44899694186940309084697670977158527577184261835625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (314297859308582163592883696840109693040289832849375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44899694186940309084697670977158527577184261835625 + (157600898764878883414469688967063990099241668412 : Int) * 7) * (314297859308582163592883696840109693040289832849375 : Int) = (46002900478294461268598958799927975507878953514509 : Int) * 7 * 44899694186940309084697670977158527577184261835625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082F02LogY ^ 2) * q11EdgeS004G007082F02LogH4)) = N3.frac (46002900478294461268598958799927975507878953514509) (314297859308582163592883696840109693040289832849375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (314297859308582163592883696840109693040289832849375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (314297859308582163592883696840109693040289832849375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46002900478294461268598958799927975507878953514509 : Int) * 314297859308582163592883696840109693040289832849375 = (46002900478294461268598958799927975507878953514509 : Int) * 314297859308582163592883696840109693040289832849375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082F02LogY ^ 2) * q11EdgeS004G007082F02LogH4)) = q11EdgeS004G007082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F02LogY ^ 2) 3 2 q11EdgeS004G007082F02LogH4 q11EdgeS004G007082F02LogH3 q11EdgeS004G007082F02LogH4_exact hBridge32
theorem q11EdgeS004G007082F02LogH2_exact : hsum (q11EdgeS004G007082F02LogY ^ 2) 2 4 = q11EdgeS004G007082F02LogH2 := by
  have hBridge1 : q11EdgeS004G007082F02LogY = N3.frac (-328371317837) (1870651937715) := rfl
  have hInt2 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328371317837 : Int) * (-328371317837 : Int) * (3499338672076884239421225 : Int) = (107827722378008074358569 : Int) * 1870651937715 * 1870651937715 := rfl
  have hBridge6 : (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) = N3.frac (107827722378008074358569) (3499338672076884239421225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F02LogY ^ 2) = (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) := pow_two q11EdgeS004G007082F02LogY
  have hBridge8 : (q11EdgeS004G007082F02LogY ^ 2) = N3.frac (107827722378008074358569) (3499338672076884239421225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F02LogH2 = N3.frac (224927318707256929711452819180578331196954053988724343535329223296930574496) (1099834653629501298414667905954989940284406439805635374118957483342602984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F02LogH3 = N3.frac (46002900478294461268598958799927975507878953514509) (314297859308582163592883696840109693040289832849375) := rfl
  have hInt19 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (314297859308582163592883696840109693040289832849375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1099834653629501298414667905954989940284406439805635374118957483342602984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107827722378008074358569 : Int) * (46002900478294461268598958799927975507878953514509 : Int) * (1099834653629501298414667905954989940284406439805635374118957483342602984375 : Int) = (4960387981356670028519237989580343140072766027597268711537726628409977621 : Int) * 3499338672076884239421225 * 314297859308582163592883696840109693040289832849375 := rfl
  have hBridge23 : ((q11EdgeS004G007082F02LogY ^ 2) * q11EdgeS004G007082F02LogH3) = N3.frac (4960387981356670028519237989580343140072766027597268711537726628409977621) (1099834653629501298414667905954989940284406439805635374118957483342602984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1099834653629501298414667905954989940284406439805635374118957483342602984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099834653629501298414667905954989940284406439805635374118957483342602984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1099834653629501298414667905954989940284406439805635374118957483342602984375 + (4960387981356670028519237989580343140072766027597268711537726628409977621 : Int) * 5) * (1099834653629501298414667905954989940284406439805635374118957483342602984375 : Int) = (224927318707256929711452819180578331196954053988724343535329223296930574496 : Int) * 5 * 1099834653629501298414667905954989940284406439805635374118957483342602984375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082F02LogY ^ 2) * q11EdgeS004G007082F02LogH3)) = N3.frac (224927318707256929711452819180578331196954053988724343535329223296930574496) (1099834653629501298414667905954989940284406439805635374118957483342602984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1099834653629501298414667905954989940284406439805635374118957483342602984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099834653629501298414667905954989940284406439805635374118957483342602984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (224927318707256929711452819180578331196954053988724343535329223296930574496 : Int) * 1099834653629501298414667905954989940284406439805635374118957483342602984375 = (224927318707256929711452819180578331196954053988724343535329223296930574496 : Int) * 1099834653629501298414667905954989940284406439805635374118957483342602984375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082F02LogY ^ 2) * q11EdgeS004G007082F02LogH3)) = q11EdgeS004G007082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F02LogY ^ 2) 2 3 q11EdgeS004G007082F02LogH3 q11EdgeS004G007082F02LogH2 q11EdgeS004G007082F02LogH3_exact hBridge32
theorem q11EdgeS004G007082F02LogH1_exact : hsum (q11EdgeS004G007082F02LogY ^ 2) 1 5 = q11EdgeS004G007082F02LogH1 := by
  have hBridge1 : q11EdgeS004G007082F02LogY = N3.frac (-328371317837) (1870651937715) := rfl
  have hInt2 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328371317837 : Int) * (-328371317837 : Int) * (3499338672076884239421225 : Int) = (107827722378008074358569 : Int) * 1870651937715 * 1870651937715 := rfl
  have hBridge6 : (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) = N3.frac (107827722378008074358569) (3499338672076884239421225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F02LogY ^ 2) = (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) := pow_two q11EdgeS004G007082F02LogY
  have hBridge8 : (q11EdgeS004G007082F02LogY ^ 2) = N3.frac (107827722378008074358569) (3499338672076884239421225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F02LogH1 = N3.frac (1307151379255462177031356514567230308118884218707928900727460480350294920034715873175233149109909349) (3848693936335999004450070342598765722219985591875012698473110536042311550409458322653788707718359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F02LogH2 = N3.frac (224927318707256929711452819180578331196954053988724343535329223296930574496) (1099834653629501298414667905954989940284406439805635374118957483342602984375) := rfl
  have hInt19 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1099834653629501298414667905954989940284406439805635374118957483342602984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3848693936335999004450070342598765722219985591875012698473110536042311550409458322653788707718359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107827722378008074358569 : Int) * (224927318707256929711452819180578331196954053988724343535329223296930574496 : Int) * (3848693936335999004450070342598765722219985591875012698473110536042311550409458322653788707718359375 : Int) = (24253400476795842214666400367641734045555688082924667903090301669524403231563098957303579870456224 : Int) * 3499338672076884239421225 * 1099834653629501298414667905954989940284406439805635374118957483342602984375 := rfl
  have hBridge23 : ((q11EdgeS004G007082F02LogY ^ 2) * q11EdgeS004G007082F02LogH2) = N3.frac (24253400476795842214666400367641734045555688082924667903090301669524403231563098957303579870456224) (3848693936335999004450070342598765722219985591875012698473110536042311550409458322653788707718359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3848693936335999004450070342598765722219985591875012698473110536042311550409458322653788707718359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3848693936335999004450070342598765722219985591875012698473110536042311550409458322653788707718359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3848693936335999004450070342598765722219985591875012698473110536042311550409458322653788707718359375 + (24253400476795842214666400367641734045555688082924667903090301669524403231563098957303579870456224 : Int) * 3) * (3848693936335999004450070342598765722219985591875012698473110536042311550409458322653788707718359375 : Int) = (1307151379255462177031356514567230308118884218707928900727460480350294920034715873175233149109909349 : Int) * 3 * 3848693936335999004450070342598765722219985591875012698473110536042311550409458322653788707718359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082F02LogY ^ 2) * q11EdgeS004G007082F02LogH2)) = N3.frac (1307151379255462177031356514567230308118884218707928900727460480350294920034715873175233149109909349) (3848693936335999004450070342598765722219985591875012698473110536042311550409458322653788707718359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3848693936335999004450070342598765722219985591875012698473110536042311550409458322653788707718359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3848693936335999004450070342598765722219985591875012698473110536042311550409458322653788707718359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1307151379255462177031356514567230308118884218707928900727460480350294920034715873175233149109909349 : Int) * 3848693936335999004450070342598765722219985591875012698473110536042311550409458322653788707718359375 = (1307151379255462177031356514567230308118884218707928900727460480350294920034715873175233149109909349 : Int) * 3848693936335999004450070342598765722219985591875012698473110536042311550409458322653788707718359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082F02LogY ^ 2) * q11EdgeS004G007082F02LogH2)) = q11EdgeS004G007082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F02LogY ^ 2) 1 4 q11EdgeS004G007082F02LogH2 q11EdgeS004G007082F02LogH1 q11EdgeS004G007082F02LogH2_exact hBridge32
theorem q11EdgeS004G007082F02LogH0_exact : hsum (q11EdgeS004G007082F02LogY ^ 2) 0 6 = q11EdgeS004G007082F02LogH0 := by
  have hBridge1 : q11EdgeS004G007082F02LogY = N3.frac (-328371317837) (1870651937715) := rfl
  have hInt2 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328371317837 : Int) * (-328371317837 : Int) * (3499338672076884239421225 : Int) = (107827722378008074358569 : Int) * 1870651937715 * 1870651937715 := rfl
  have hBridge6 : (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) = N3.frac (107827722378008074358569) (3499338672076884239421225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F02LogY ^ 2) = (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) := pow_two q11EdgeS004G007082F02LogY
  have hBridge8 : (q11EdgeS004G007082F02LogY ^ 2) = N3.frac (107827722378008074358569) (3499338672076884239421225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F02LogH0 = N3.frac (13608830684436759526459861748034548514677747074727703948020484790430510382409716302487978673421970968404546435657331464095956) (13467883528408371208085905078071182323669061537884375000422419416278504426060926123933220516596436932550811635284056552734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F02LogH1 = N3.frac (1307151379255462177031356514567230308118884218707928900727460480350294920034715873175233149109909349) (3848693936335999004450070342598765722219985591875012698473110536042311550409458322653788707718359375) := rfl
  have hInt19 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3848693936335999004450070342598765722219985591875012698473110536042311550409458322653788707718359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13467883528408371208085905078071182323669061537884375000422419416278504426060926123933220516596436932550811635284056552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107827722378008074358569 : Int) * (1307151379255462177031356514567230308118884218707928900727460480350294920034715873175233149109909349 : Int) * (13467883528408371208085905078071182323669061537884375000422419416278504426060926123933220516596436932550811635284056552734375 : Int) = (140947156028388318373956669963366191008685536843328947598065374152005956348790178554758156825534035853734800373274911361581 : Int) * 3499338672076884239421225 * 3848693936335999004450070342598765722219985591875012698473110536042311550409458322653788707718359375 := rfl
  have hBridge23 : ((q11EdgeS004G007082F02LogY ^ 2) * q11EdgeS004G007082F02LogH1) = N3.frac (140947156028388318373956669963366191008685536843328947598065374152005956348790178554758156825534035853734800373274911361581) (13467883528408371208085905078071182323669061537884375000422419416278504426060926123933220516596436932550811635284056552734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13467883528408371208085905078071182323669061537884375000422419416278504426060926123933220516596436932550811635284056552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13467883528408371208085905078071182323669061537884375000422419416278504426060926123933220516596436932550811635284056552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13467883528408371208085905078071182323669061537884375000422419416278504426060926123933220516596436932550811635284056552734375 + (140947156028388318373956669963366191008685536843328947598065374152005956348790178554758156825534035853734800373274911361581 : Int) * 1) * (13467883528408371208085905078071182323669061537884375000422419416278504426060926123933220516596436932550811635284056552734375 : Int) = (13608830684436759526459861748034548514677747074727703948020484790430510382409716302487978673421970968404546435657331464095956 : Int) * 1 * 13467883528408371208085905078071182323669061537884375000422419416278504426060926123933220516596436932550811635284056552734375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082F02LogY ^ 2) * q11EdgeS004G007082F02LogH1)) = N3.frac (13608830684436759526459861748034548514677747074727703948020484790430510382409716302487978673421970968404546435657331464095956) (13467883528408371208085905078071182323669061537884375000422419416278504426060926123933220516596436932550811635284056552734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13467883528408371208085905078071182323669061537884375000422419416278504426060926123933220516596436932550811635284056552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13467883528408371208085905078071182323669061537884375000422419416278504426060926123933220516596436932550811635284056552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13608830684436759526459861748034548514677747074727703948020484790430510382409716302487978673421970968404546435657331464095956 : Int) * 13467883528408371208085905078071182323669061537884375000422419416278504426060926123933220516596436932550811635284056552734375 = (13608830684436759526459861748034548514677747074727703948020484790430510382409716302487978673421970968404546435657331464095956 : Int) * 13467883528408371208085905078071182323669061537884375000422419416278504426060926123933220516596436932550811635284056552734375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082F02LogY ^ 2) * q11EdgeS004G007082F02LogH1)) = q11EdgeS004G007082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F02LogY ^ 2) 0 5 q11EdgeS004G007082F02LogH1 q11EdgeS004G007082F02LogH0 q11EdgeS004G007082F02LogH1_exact hBridge32
theorem q11EdgeS004G007082F02LogP0_exact : (q11EdgeS004G007082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G007082F02LogP0 := by
  have hBridge1 : q11EdgeS004G007082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G007082F02LogP1_exact : (q11EdgeS004G007082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G007082F02LogP1 := by
  have hBridge1 : q11EdgeS004G007082F02LogP1 = N3.frac (107827722378008074358569) (3499338672076884239421225) := rfl
  have hBridge2 : q11EdgeS004G007082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082F02LogY = N3.frac (-328371317837) (1870651937715) := rfl
  have hInt4 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-328371317837 : Int) * (-328371317837 : Int) * (3499338672076884239421225 : Int) = (107827722378008074358569 : Int) * 1870651937715 * 1870651937715 := rfl
  have hBridge8 : (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) = N3.frac (107827722378008074358569) (3499338672076884239421225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F02LogY ^ 2) = (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) := pow_two q11EdgeS004G007082F02LogY
  have hBridge10 : (q11EdgeS004G007082F02LogY ^ 2) = N3.frac (107827722378008074358569) (3499338672076884239421225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (107827722378008074358569 : Int) * (3499338672076884239421225 : Int) = (107827722378008074358569 : Int) * 1 * 3499338672076884239421225 := rfl
  have hBridge15 : (q11EdgeS004G007082F02LogP0 * (q11EdgeS004G007082F02LogY ^ 2)) = N3.frac (107827722378008074358569) (3499338672076884239421225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107827722378008074358569 : Int) * 3499338672076884239421225 = (107827722378008074358569 : Int) * 3499338672076884239421225 := rfl
  have hBridge19 : (q11EdgeS004G007082F02LogP0 * (q11EdgeS004G007082F02LogY ^ 2)) = q11EdgeS004G007082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F02LogY ^ 2) 0 q11EdgeS004G007082F02LogP0 q11EdgeS004G007082F02LogP1 q11EdgeS004G007082F02LogP0_exact hBridge19
theorem q11EdgeS004G007082F02LogP2_exact : (q11EdgeS004G007082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G007082F02LogP2 := by
  have hBridge1 : q11EdgeS004G007082F02LogP2 = N3.frac (11626817713228783254272317179909430300783727761) (12245371141892811568553910266497780248322980500625) := rfl
  have hBridge2 : q11EdgeS004G007082F02LogP1 = N3.frac (107827722378008074358569) (3499338672076884239421225) := rfl
  have hBridge3 : q11EdgeS004G007082F02LogY = N3.frac (-328371317837) (1870651937715) := rfl
  have hInt4 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-328371317837 : Int) * (-328371317837 : Int) * (3499338672076884239421225 : Int) = (107827722378008074358569 : Int) * 1870651937715 * 1870651937715 := rfl
  have hBridge8 : (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) = N3.frac (107827722378008074358569) (3499338672076884239421225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F02LogY ^ 2) = (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) := pow_two q11EdgeS004G007082F02LogY
  have hBridge10 : (q11EdgeS004G007082F02LogY ^ 2) = N3.frac (107827722378008074358569) (3499338672076884239421225) := hBridge9.trans hBridge8
  have hInt11 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12245371141892811568553910266497780248322980500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107827722378008074358569 : Int) * (107827722378008074358569 : Int) * (12245371141892811568553910266497780248322980500625 : Int) = (11626817713228783254272317179909430300783727761 : Int) * 3499338672076884239421225 * 3499338672076884239421225 := rfl
  have hBridge15 : (q11EdgeS004G007082F02LogP1 * (q11EdgeS004G007082F02LogY ^ 2)) = N3.frac (11626817713228783254272317179909430300783727761) (12245371141892811568553910266497780248322980500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12245371141892811568553910266497780248322980500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12245371141892811568553910266497780248322980500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11626817713228783254272317179909430300783727761 : Int) * 12245371141892811568553910266497780248322980500625 = (11626817713228783254272317179909430300783727761 : Int) * 12245371141892811568553910266497780248322980500625 := rfl
  have hBridge19 : (q11EdgeS004G007082F02LogP1 * (q11EdgeS004G007082F02LogY ^ 2)) = q11EdgeS004G007082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F02LogY ^ 2) 1 q11EdgeS004G007082F02LogP1 q11EdgeS004G007082F02LogP2 q11EdgeS004G007082F02LogP1_exact hBridge19
theorem q11EdgeS004G007082F02LogP3_exact : (q11EdgeS004G007082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G007082F02LogP3 := by
  have hBridge1 : q11EdgeS004G007082F02LogP3 = N3.frac (1253693272521739937835643809096760507047129920456232576997662793534009) (42850700790759790847324723608635971699392458693726053537102239610750765625) := rfl
  have hBridge2 : q11EdgeS004G007082F02LogP2 = N3.frac (11626817713228783254272317179909430300783727761) (12245371141892811568553910266497780248322980500625) := rfl
  have hBridge3 : q11EdgeS004G007082F02LogY = N3.frac (-328371317837) (1870651937715) := rfl
  have hInt4 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-328371317837 : Int) * (-328371317837 : Int) * (3499338672076884239421225 : Int) = (107827722378008074358569 : Int) * 1870651937715 * 1870651937715 := rfl
  have hBridge8 : (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) = N3.frac (107827722378008074358569) (3499338672076884239421225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F02LogY ^ 2) = (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) := pow_two q11EdgeS004G007082F02LogY
  have hBridge10 : (q11EdgeS004G007082F02LogY ^ 2) = N3.frac (107827722378008074358569) (3499338672076884239421225) := hBridge9.trans hBridge8
  have hInt11 : (12245371141892811568553910266497780248322980500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42850700790759790847324723608635971699392458693726053537102239610750765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11626817713228783254272317179909430300783727761 : Int) * (107827722378008074358569 : Int) * (42850700790759790847324723608635971699392458693726053537102239610750765625 : Int) = (1253693272521739937835643809096760507047129920456232576997662793534009 : Int) * 12245371141892811568553910266497780248322980500625 * 3499338672076884239421225 := rfl
  have hBridge15 : (q11EdgeS004G007082F02LogP2 * (q11EdgeS004G007082F02LogY ^ 2)) = N3.frac (1253693272521739937835643809096760507047129920456232576997662793534009) (42850700790759790847324723608635971699392458693726053537102239610750765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42850700790759790847324723608635971699392458693726053537102239610750765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42850700790759790847324723608635971699392458693726053537102239610750765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1253693272521739937835643809096760507047129920456232576997662793534009 : Int) * 42850700790759790847324723608635971699392458693726053537102239610750765625 = (1253693272521739937835643809096760507047129920456232576997662793534009 : Int) * 42850700790759790847324723608635971699392458693726053537102239610750765625 := rfl
  have hBridge19 : (q11EdgeS004G007082F02LogP2 * (q11EdgeS004G007082F02LogY ^ 2)) = q11EdgeS004G007082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F02LogY ^ 2) 2 q11EdgeS004G007082F02LogP2 q11EdgeS004G007082F02LogP3 q11EdgeS004G007082F02LogP2_exact hBridge19
theorem q11EdgeS004G007082F02LogP4_exact : (q11EdgeS004G007082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G007082F02LogP4 := by
  have hBridge1 : q11EdgeS004G007082F02LogP4 = N3.frac (135182890136650592755474662403285775650936049853002086190663584525942593984223345803362073121) (149949114402701259913639104257094768398181256826299196044406904001648501964004869713783975625390625) := rfl
  have hBridge2 : q11EdgeS004G007082F02LogP3 = N3.frac (1253693272521739937835643809096760507047129920456232576997662793534009) (42850700790759790847324723608635971699392458693726053537102239610750765625) := rfl
  have hBridge3 : q11EdgeS004G007082F02LogY = N3.frac (-328371317837) (1870651937715) := rfl
  have hInt4 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-328371317837 : Int) * (-328371317837 : Int) * (3499338672076884239421225 : Int) = (107827722378008074358569 : Int) * 1870651937715 * 1870651937715 := rfl
  have hBridge8 : (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) = N3.frac (107827722378008074358569) (3499338672076884239421225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F02LogY ^ 2) = (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) := pow_two q11EdgeS004G007082F02LogY
  have hBridge10 : (q11EdgeS004G007082F02LogY ^ 2) = N3.frac (107827722378008074358569) (3499338672076884239421225) := hBridge9.trans hBridge8
  have hInt11 : (42850700790759790847324723608635971699392458693726053537102239610750765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (149949114402701259913639104257094768398181256826299196044406904001648501964004869713783975625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1253693272521739937835643809096760507047129920456232576997662793534009 : Int) * (107827722378008074358569 : Int) * (149949114402701259913639104257094768398181256826299196044406904001648501964004869713783975625390625 : Int) = (135182890136650592755474662403285775650936049853002086190663584525942593984223345803362073121 : Int) * 42850700790759790847324723608635971699392458693726053537102239610750765625 * 3499338672076884239421225 := rfl
  have hBridge15 : (q11EdgeS004G007082F02LogP3 * (q11EdgeS004G007082F02LogY ^ 2)) = N3.frac (135182890136650592755474662403285775650936049853002086190663584525942593984223345803362073121) (149949114402701259913639104257094768398181256826299196044406904001648501964004869713783975625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (149949114402701259913639104257094768398181256826299196044406904001648501964004869713783975625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (149949114402701259913639104257094768398181256826299196044406904001648501964004869713783975625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (135182890136650592755474662403285775650936049853002086190663584525942593984223345803362073121 : Int) * 149949114402701259913639104257094768398181256826299196044406904001648501964004869713783975625390625 = (135182890136650592755474662403285775650936049853002086190663584525942593984223345803362073121 : Int) * 149949114402701259913639104257094768398181256826299196044406904001648501964004869713783975625390625 := rfl
  have hBridge19 : (q11EdgeS004G007082F02LogP3 * (q11EdgeS004G007082F02LogY ^ 2)) = q11EdgeS004G007082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F02LogY ^ 2) 3 q11EdgeS004G007082F02LogP3 q11EdgeS004G007082F02LogP4 q11EdgeS004G007082F02LogP3_exact hBridge19
theorem q11EdgeS004G007082F02LogP5_exact : (q11EdgeS004G007082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G007082F02LogP5 := by
  have hBridge1 : q11EdgeS004G007082F02LogP5 = N3.frac (14576463147911526113553816987529346988047562972017859606668702166442683223977521143617755601128721228482114150923849) (524722734873053423691658639405370739883210189787702922094379977257604068547828290542852747399861179190291362413664541015625) := rfl
  have hBridge2 : q11EdgeS004G007082F02LogP4 = N3.frac (135182890136650592755474662403285775650936049853002086190663584525942593984223345803362073121) (149949114402701259913639104257094768398181256826299196044406904001648501964004869713783975625390625) := rfl
  have hBridge3 : q11EdgeS004G007082F02LogY = N3.frac (-328371317837) (1870651937715) := rfl
  have hInt4 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-328371317837 : Int) * (-328371317837 : Int) * (3499338672076884239421225 : Int) = (107827722378008074358569 : Int) * 1870651937715 * 1870651937715 := rfl
  have hBridge8 : (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) = N3.frac (107827722378008074358569) (3499338672076884239421225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F02LogY ^ 2) = (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) := pow_two q11EdgeS004G007082F02LogY
  have hBridge10 : (q11EdgeS004G007082F02LogY ^ 2) = N3.frac (107827722378008074358569) (3499338672076884239421225) := hBridge9.trans hBridge8
  have hInt11 : (149949114402701259913639104257094768398181256826299196044406904001648501964004869713783975625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (524722734873053423691658639405370739883210189787702922094379977257604068547828290542852747399861179190291362413664541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135182890136650592755474662403285775650936049853002086190663584525942593984223345803362073121 : Int) * (107827722378008074358569 : Int) * (524722734873053423691658639405370739883210189787702922094379977257604068547828290542852747399861179190291362413664541015625 : Int) = (14576463147911526113553816987529346988047562972017859606668702166442683223977521143617755601128721228482114150923849 : Int) * 149949114402701259913639104257094768398181256826299196044406904001648501964004869713783975625390625 * 3499338672076884239421225 := rfl
  have hBridge15 : (q11EdgeS004G007082F02LogP4 * (q11EdgeS004G007082F02LogY ^ 2)) = N3.frac (14576463147911526113553816987529346988047562972017859606668702166442683223977521143617755601128721228482114150923849) (524722734873053423691658639405370739883210189787702922094379977257604068547828290542852747399861179190291362413664541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (524722734873053423691658639405370739883210189787702922094379977257604068547828290542852747399861179190291362413664541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (524722734873053423691658639405370739883210189787702922094379977257604068547828290542852747399861179190291362413664541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14576463147911526113553816987529346988047562972017859606668702166442683223977521143617755601128721228482114150923849 : Int) * 524722734873053423691658639405370739883210189787702922094379977257604068547828290542852747399861179190291362413664541015625 = (14576463147911526113553816987529346988047562972017859606668702166442683223977521143617755601128721228482114150923849 : Int) * 524722734873053423691658639405370739883210189787702922094379977257604068547828290542852747399861179190291362413664541015625 := rfl
  have hBridge19 : (q11EdgeS004G007082F02LogP4 * (q11EdgeS004G007082F02LogY ^ 2)) = q11EdgeS004G007082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F02LogY ^ 2) 4 q11EdgeS004G007082F02LogP4 q11EdgeS004G007082F02LogP5 q11EdgeS004G007082F02LogP4_exact hBridge19
theorem q11EdgeS004G007082F02LogP6_exact : (q11EdgeS004G007082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G007082F02LogP6 := by
  have hBridge1 : q11EdgeS004G007082F02LogP6 = N3.frac (1571746821566269683868702333238863555684059019755206264306315774136684938929327868130177292954071604771523032440645188956450670139439612081) (1836182558259221764623961888777896588103546432860883159558445411196642277221447820406194379172898773828918915432898302402984999319966461523681640625) := rfl
  have hBridge2 : q11EdgeS004G007082F02LogP5 = N3.frac (14576463147911526113553816987529346988047562972017859606668702166442683223977521143617755601128721228482114150923849) (524722734873053423691658639405370739883210189787702922094379977257604068547828290542852747399861179190291362413664541015625) := rfl
  have hBridge3 : q11EdgeS004G007082F02LogY = N3.frac (-328371317837) (1870651937715) := rfl
  have hInt4 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-328371317837 : Int) * (-328371317837 : Int) * (3499338672076884239421225 : Int) = (107827722378008074358569 : Int) * 1870651937715 * 1870651937715 := rfl
  have hBridge8 : (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) = N3.frac (107827722378008074358569) (3499338672076884239421225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F02LogY ^ 2) = (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) := pow_two q11EdgeS004G007082F02LogY
  have hBridge10 : (q11EdgeS004G007082F02LogY ^ 2) = N3.frac (107827722378008074358569) (3499338672076884239421225) := hBridge9.trans hBridge8
  have hInt11 : (524722734873053423691658639405370739883210189787702922094379977257604068547828290542852747399861179190291362413664541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1836182558259221764623961888777896588103546432860883159558445411196642277221447820406194379172898773828918915432898302402984999319966461523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14576463147911526113553816987529346988047562972017859606668702166442683223977521143617755601128721228482114150923849 : Int) * (107827722378008074358569 : Int) * (1836182558259221764623961888777896588103546432860883159558445411196642277221447820406194379172898773828918915432898302402984999319966461523681640625 : Int) = (1571746821566269683868702333238863555684059019755206264306315774136684938929327868130177292954071604771523032440645188956450670139439612081 : Int) * 524722734873053423691658639405370739883210189787702922094379977257604068547828290542852747399861179190291362413664541015625 * 3499338672076884239421225 := rfl
  have hBridge15 : (q11EdgeS004G007082F02LogP5 * (q11EdgeS004G007082F02LogY ^ 2)) = N3.frac (1571746821566269683868702333238863555684059019755206264306315774136684938929327868130177292954071604771523032440645188956450670139439612081) (1836182558259221764623961888777896588103546432860883159558445411196642277221447820406194379172898773828918915432898302402984999319966461523681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1836182558259221764623961888777896588103546432860883159558445411196642277221447820406194379172898773828918915432898302402984999319966461523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1836182558259221764623961888777896588103546432860883159558445411196642277221447820406194379172898773828918915432898302402984999319966461523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1571746821566269683868702333238863555684059019755206264306315774136684938929327868130177292954071604771523032440645188956450670139439612081 : Int) * 1836182558259221764623961888777896588103546432860883159558445411196642277221447820406194379172898773828918915432898302402984999319966461523681640625 = (1571746821566269683868702333238863555684059019755206264306315774136684938929327868130177292954071604771523032440645188956450670139439612081 : Int) * 1836182558259221764623961888777896588103546432860883159558445411196642277221447820406194379172898773828918915432898302402984999319966461523681640625 := rfl
  have hBridge19 : (q11EdgeS004G007082F02LogP5 * (q11EdgeS004G007082F02LogY ^ 2)) = q11EdgeS004G007082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F02LogY ^ 2) 5 q11EdgeS004G007082F02LogP5 q11EdgeS004G007082F02LogP6 q11EdgeS004G007082F02LogP5_exact hBridge19
def q11EdgeS004G007082F02LogPositive : QI := ⟨((3420564025673 : Rat) / 1099511627776), ((3420564026357 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G007082F02LogPositive_exact : logPos q11EdgeS004G007082F02LogArgument q11EdgeS004G007082F02LogK = q11EdgeS004G007082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G007082F02LogArgument q11EdgeS004G007082F02LogK q11EdgeS004G007082F02LogDown q11EdgeS004G007082F02LogUp q11EdgeS004G007082F02LogY q11EdgeS004G007082F02LogH0 q11EdgeS004G007082F02LogP6 q11EdgeS004G007082F02LogPositive
    q11EdgeS004G007082F02LogDown_exact q11EdgeS004G007082F02LogUp_exact q11EdgeS004G007082F02LogY_exact q11EdgeS004G007082F02LogH0_exact q11EdgeS004G007082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F02LogDown = N3.frac (771140309939) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G007082F02LogUp = N3.frac (192785077485) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G007082F02LogY = N3.frac (-328371317837) (1870651937715) := rfl
  have hBridge7 : q11EdgeS004G007082F02LogH0 = N3.frac (13608830684436759526459861748034548514677747074727703948020484790430510382409716302487978673421970968404546435657331464095956) (13467883528408371208085905078071182323669061537884375000422419416278504426060926123933220516596436932550811635284056552734375) := rfl
  have hBridge8 : q11EdgeS004G007082F02LogP6 = N3.frac (1571746821566269683868702333238863555684059019755206264306315774136684938929327868130177292954071604771523032440645188956450670139439612081) (1836182558259221764623961888777896588103546432860883159558445411196642277221447820406194379172898773828918915432898302402984999319966461523681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (771140309939 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771140309938 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G007082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1870651937715 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1870651937714 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-328371317837 : Int) * 1 < (0 : Int) * 1870651937715 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328371317836 rfl
  have hBridge16 : q11EdgeS004G007082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G007082F02LogY) = N3.frac (328371317837) (1870651937715) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-328371317837) (1870651937715))
  have hInt18 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13467883528408371208085905078071182323669061537884375000422419416278504426060926123933220516596436932550811635284056552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25193722419337050850232913810473415568472586274238983976161902824589823518713075398383143196631518064540966543240088254818201675439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-328371317837 : Int) * (13608830684436759526459861748034548514677747074727703948020484790430510382409716302487978673421970968404546435657331464095956 : Int) * (25193722419337050850232913810473415568472586274238983976161902824589823518713075398383143196631518064540966543240088254818201675439453125 : Int) = (-4468749666069101411789488873486931140370042744306507863344674338105281460844389365921280478841923653284956002419059060215913721542367172 : Int) * 1870651937715 * 13467883528408371208085905078071182323669061537884375000422419416278504426060926123933220516596436932550811635284056552734375 := rfl
  have hBridge22 : (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogH0) = N3.frac (-4468749666069101411789488873486931140370042744306507863344674338105281460844389365921280478841923653284956002419059060215913721542367172) (25193722419337050850232913810473415568472586274238983976161902824589823518713075398383143196631518064540966543240088254818201675439453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25193722419337050850232913810473415568472586274238983976161902824589823518713075398383143196631518064540966543240088254818201675439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25193722419337050850232913810473415568472586274238983976161902824589823518713075398383143196631518064540966543240088254818201675439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4468749666069101411789488873486931140370042744306507863344674338105281460844389365921280478841923653284956002419059060215913721542367172 : Int) * (25193722419337050850232913810473415568472586274238983976161902824589823518713075398383143196631518064540966543240088254818201675439453125 : Int) = (-8937499332138202823578977746973862280740085488613015726689348676210562921688778731842560957683847306569912004838118120431827443084734344 : Int) * 1 * 25193722419337050850232913810473415568472586274238983976161902824589823518713075398383143196631518064540966543240088254818201675439453125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogH0)) = N3.frac (-8937499332138202823578977746973862280740085488613015726689348676210562921688778731842560957683847306569912004838118120431827443084734344) (25193722419337050850232913810473415568472586274238983976161902824589823518713075398383143196631518064540966543240088254818201675439453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1836182558259221764623961888777896588103546432860883159558445411196642277221447820406194379172898773828918915432898302402984999319966461523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3434858460606099071261715945562683565797786351694687233454217432248048832785991571400610833788724530276614699058167427448677929777973218538087052395926513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (328371317837 : Int) * (1571746821566269683868702333238863555684059019755206264306315774136684938929327868130177292954071604771523032440645188956450670139439612081 : Int) * (3434858460606099071261715945562683565797786351694687233454217432248048832785991571400610833788724530276614699058167427448677929777973218538087052395926513671875 : Int) = (516116575103832068520107165644722354284206092330303498152022645395524074362693255866556070755781707573686435452133163180163585355769569967718035988797 : Int) * 1870651937715 * 1836182558259221764623961888777896588103546432860883159558445411196642277221447820406194379172898773828918915432898302402984999319966461523681640625 := rfl
  have hBridge32 : ((-q11EdgeS004G007082F02LogY) * q11EdgeS004G007082F02LogP6) = N3.frac (516116575103832068520107165644722354284206092330303498152022645395524074362693255866556070755781707573686435452133163180163585355769569967718035988797) (3434858460606099071261715945562683565797786351694687233454217432248048832785991571400610833788724530276614699058167427448677929777973218538087052395926513671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1870651937715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-328371317837 : Int) * (-328371317837 : Int) * (3499338672076884239421225 : Int) = (107827722378008074358569 : Int) * 1870651937715 * 1870651937715 := rfl
  have hBridge37 : (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) = N3.frac (107827722378008074358569) (3499338672076884239421225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G007082F02LogY ^ 2) = (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogY) := pow_two q11EdgeS004G007082F02LogY
  have hBridge39 : (q11EdgeS004G007082F02LogY ^ 2) = N3.frac (107827722378008074358569) (3499338672076884239421225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3499338672076884239421225 - (107827722378008074358569 : Int) * 1) * (3499338672076884239421225 : Int) = (3391510949698876165062656 : Int) * 1 * 3499338672076884239421225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G007082F02LogY ^ 2)) = N3.frac (3391510949698876165062656) (3499338672076884239421225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3434858460606099071261715945562683565797786351694687233454217432248048832785991571400610833788724530276614699058167427448677929777973218538087052395926513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3499338672076884239421225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3329017614890480625507039903931973384127788045847392303634492709349049847124240467996420788334168761212366772999124629776378623646695643720702125670400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3391510949698876165062656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (516116575103832068520107165644722354284206092330303498152022645395524074362693255866556070755781707573686435452133163180163585355769569967718035988797 : Int) * 3499338672076884239421225 * (3329017614890480625507039903931973384127788045847392303634492709349049847124240467996420788334168761212366772999124629776378623646695643720702125670400000000000 : Int) = (516116575103832068520107165644722354284206092330303498152022645395524074362693255866556070755781707573686435452133163180163585355769569967718035988797 : Int) * 3434858460606099071261715945562683565797786351694687233454217432248048832785991571400610833788724530276614699058167427448677929777973218538087052395926513671875 * (3391510949698876165062656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G007082F02LogY) * q11EdgeS004G007082F02LogP6) / ((1 : Rat) - (q11EdgeS004G007082F02LogY ^ 2))) = N3.frac (516116575103832068520107165644722354284206092330303498152022645395524074362693255866556070755781707573686435452133163180163585355769569967718035988797) (3329017614890480625507039903931973384127788045847392303634492709349049847124240467996420788334168761212366772999124629776378623646695643720702125670400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3329017614890480625507039903931973384127788045847392303634492709349049847124240467996420788334168761212366772999124629776378623646695643720702125670400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1664508807445240312753519951965986692063894022923696151817246354674524923562120233998210394167084380606183386499562314888189311823347821860351062835200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (516116575103832068520107165644722354284206092330303498152022645395524074362693255866556070755781707573686435452133163180163585355769569967718035988797 : Int) * (1664508807445240312753519951965986692063894022923696151817246354674524923562120233998210394167084380606183386499562314888189311823347821860351062835200000000000 : Int) = (516116575103832068520107165644722354284206092330303498152022645395524074362693255866556070755781707573686435452133163180163585355769569967718035988797 : Int) * 1 * 3329017614890480625507039903931973384127788045847392303634492709349049847124240467996420788334168761212366772999124629776378623646695643720702125670400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G007082F02LogY) * q11EdgeS004G007082F02LogP6) / ((1 : Rat) - (q11EdgeS004G007082F02LogY ^ 2)))) = N3.frac (516116575103832068520107165644722354284206092330303498152022645395524074362693255866556070755781707573686435452133163180163585355769569967718035988797) (1664508807445240312753519951965986692063894022923696151817246354674524923562120233998210394167084380606183386499562314888189311823347821860351062835200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G007082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G007082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G007082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G007082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((192785077485 : Int) * 1099511627776 - (771140309939 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G007082F02LogUp - q11EdgeS004G007082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (771140309939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (771140309939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (771140309939 : Int) = (1 : Int) * 1099511627776 * (771140309939 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G007082F02LogUp - q11EdgeS004G007082F02LogDown) / q11EdgeS004G007082F02LogDown) = N3.frac (1) (771140309939) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (25193722419337050850232913810473415568472586274238983976161902824589823518713075398383143196631518064540966543240088254818201675439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1664508807445240312753519951965986692063894022923696151817246354674524923562120233998210394167084380606183386499562314888189311823347821860351062835200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (25633435634656700816404207260276195057783967953024920737985593861987683822856651603572440070173099461335224152093259649278115402079556456649406367662080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8937499332138202823578977746973862280740085488613015726689348676210562921688778731842560957683847306569912004838118120431827443084734344 : Int) * 1664508807445240312753519951965986692063894022923696151817246354674524923562120233998210394167084380606183386499562314888189311823347821860351062835200000000000 - (516116575103832068520107165644722354284206092330303498152022645395524074362693255866556070755781707573686435452133163180163585355769569967718035988797 : Int) * 25193722419337050850232913810473415568472586274238983976161902824589823518713075398383143196631518064540966543240088254818201675439453125) * (25633435634656700816404207260276195057783967953024920737985593861987683822856651603572440070173099461335224152093259649278115402079556456649406367662080000000000 : Int) = (-9093488062310127571352698292983261647075037080039744707114329057613545911364141370387499680219878987673985752375016242313554680684546724104128560898586116744773 : Int) * 25193722419337050850232913810473415568472586274238983976161902824589823518713075398383143196631518064540966543240088254818201675439453125 * 1664508807445240312753519951965986692063894022923696151817246354674524923562120233998210394167084380606183386499562314888189311823347821860351062835200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082F02LogY) * q11EdgeS004G007082F02LogP6) / ((1 : Rat) - (q11EdgeS004G007082F02LogY ^ 2))))) = N3.frac (-9093488062310127571352698292983261647075037080039744707114329057613545911364141370387499680219878987673985752375016242313554680684546724104128560898586116744773) (25633435634656700816404207260276195057783967953024920737985593861987683822856651603572440070173099461335224152093259649278115402079556456649406367662080000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G007082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25633435634656700816404207260276195057783967953024920737985593861987683822856651603572440070173099461335224152093259649278115402079556456649406367662080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (250326519869694343910197336526134717361171562041258991581890565058473474832584488316137110060284174427101798360285738762481595723433168521966859059200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9093488062310127571352698292983261647075037080039744707114329057613545911364141370387499680219878987673985752375016242313554680684546724104128560898586116744773 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 25633435634656700816404207260276195057783967953024920737985593861987683822856651603572440070173099461335224152093259649278115402079556456649406367662080000000000) * (250326519869694343910197336526134717361171562041258991581890565058473474832584488316137110060284174427101798360285738762481595723433168521966859059200000000000000000000 : Int) = (778762012976811473271110080625642999986027290739840696661812442298955390361868600684269923013400848809374896281425727062847438138879715735379549101951597520281193774307 : Int) * 25633435634656700816404207260276195057783967953024920737985593861987683822856651603572440070173099461335224152093259649278115402079556456649406367662080000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082F02LogY) * q11EdgeS004G007082F02LogP6) / ((1 : Rat) - (q11EdgeS004G007082F02LogY ^ 2))))) + ((q11EdgeS004G007082F02LogK : Rat) * L2.lo)) = N3.frac (778762012976811473271110080625642999986027290739840696661812442298955390361868600684269923013400848809374896281425727062847438138879715735379549101951597520281193774307) (250326519869694343910197336526134717361171562041258991581890565058473474832584488316137110060284174427101798360285738762481595723433168521966859059200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (25193722419337050850232913810473415568472586274238983976161902824589823518713075398383143196631518064540966543240088254818201675439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1664508807445240312753519951965986692063894022923696151817246354674524923562120233998210394167084380606183386499562314888189311823347821860351062835200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (128167178173283504082021036301380975288919839765124603689927969309938419114283258017862200350865497306676120760466298246390577010397782283247031838310400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8937499332138202823578977746973862280740085488613015726689348676210562921688778731842560957683847306569912004838118120431827443084734344 : Int) * 1664508807445240312753519951965986692063894022923696151817246354674524923562120233998210394167084380606183386499562314888189311823347821860351062835200000000000 + (516116575103832068520107165644722354284206092330303498152022645395524074362693255866556070755781707573686435452133163180163585355769569967718035988797 : Int) * 25193722419337050850232913810473415568472586274238983976161902824589823518713075398383143196631518064540966543240088254818201675439453125) * (128167178173283504082021036301380975288919839765124603689927969309938419114283258017862200350865497306676120760466298246390577010397782283247031838310400000000000 : Int) = (-45467440232068685290773352912819804726087942840430985316704906572656242165909999400082736997649760041979545795527370151939266273677541475732129029464353041449127 : Int) * 25193722419337050850232913810473415568472586274238983976161902824589823518713075398383143196631518064540966543240088254818201675439453125 * 1664508807445240312753519951965986692063894022923696151817246354674524923562120233998210394167084380606183386499562314888189311823347821860351062835200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F02LogY) * q11EdgeS004G007082F02LogP6) / ((1 : Rat) - (q11EdgeS004G007082F02LogY ^ 2))))) = N3.frac (-45467440232068685290773352912819804726087942840430985316704906572656242165909999400082736997649760041979545795527370151939266273677541475732129029464353041449127) (128167178173283504082021036301380975288919839765124603689927969309938419114283258017862200350865497306676120760466298246390577010397782283247031838310400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (128167178173283504082021036301380975288919839765124603689927969309938419114283258017862200350865497306676120760466298246390577010397782283247031838310400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (771140309939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (128167178173283504082021036301380975288919839765124603689927969309938419114283258017862200350865497306676120760466298246390577010397782283247031838310400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-45467440232068685290773352912819804726087942840430985316704906572656242165909999400082736997649760041979545795527370151939266273677541475732129029464353041449127 : Int) * 771140309939 + (1 : Int) * 128167178173283504082021036301380975288919839765124603689927969309938419114283258017862200350865497306676120760466298246390577010397782283247031838310400000000000) * (128167178173283504082021036301380975288919839765124603689927969309938419114283258017862200350865497306676120760466298246390577010397782283247031838310400000000000 : Int) = (-45467440231902480546291220998985043470973032024977790554382379970212645238576505665743228308481932425251660072724113829038100681720143115737436128190753041449127 : Int) * 128167178173283504082021036301380975288919839765124603689927969309938419114283258017862200350865497306676120760466298246390577010397782283247031838310400000000000 * 771140309939 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F02LogY) * q11EdgeS004G007082F02LogP6) / ((1 : Rat) - (q11EdgeS004G007082F02LogY ^ 2))))) + ((q11EdgeS004G007082F02LogUp - q11EdgeS004G007082F02LogDown) / q11EdgeS004G007082F02LogDown)) = N3.frac (-45467440231902480546291220998985043470973032024977790554382379970212645238576505665743228308481932425251660072724113829038100681720143115737436128190753041449127) (128167178173283504082021036301380975288919839765124603689927969309938419114283258017862200350865497306676120760466298246390577010397782283247031838310400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G007082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (128167178173283504082021036301380975288919839765124603689927969309938419114283258017862200350865497306676120760466298246390577010397782283247031838310400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (250326519869694343910197336526134717361171562041258991581890565058473474832584488316137110060284174427101798360285738762481595723433168521966859059200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-45467440231902480546291220998985043470973032024977790554382379970212645238576505665743228308481932425251660072724113829038100681720143115737436128190753041449127 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 128167178173283504082021036301380975288919839765124603689927969309938419114283258017862200350865497306676120760466298246390577010397782283247031838310400000000000) * (250326519869694343910197336526134717361171562041258991581890565058473474832584488316137110060284174427101798360285738762481595723433168521966859059200000000000000000000 : Int) = (778762013132374280519377866478763473198551233233449754977503583933097396878848758951347974162207252721889700365225131103986214165256516508846657620221453875146375725853 : Int) * 128167178173283504082021036301380975288919839765124603689927969309938419114283258017862200350865497306676120760466298246390577010397782283247031838310400000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F02LogY) * q11EdgeS004G007082F02LogP6) / ((1 : Rat) - (q11EdgeS004G007082F02LogY ^ 2))))) + ((q11EdgeS004G007082F02LogUp - q11EdgeS004G007082F02LogDown) / q11EdgeS004G007082F02LogDown)) + ((q11EdgeS004G007082F02LogK : Rat) * L2.hi)) = N3.frac (778762013132374280519377866478763473198551233233449754977503583933097396878848758951347974162207252721889700365225131103986214165256516508846657620221453875146375725853) (250326519869694343910197336526134717361171562041258991581890565058473474832584488316137110060284174427101798360285738762481595723433168521966859059200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (250326519869694343910197336526134717361171562041258991581890565058473474832584488316137110060284174427101798360285738762481595723433168521966859059200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3420564025673 : Int) * 250326519869694343910197336526134717361171562041258991581890565058473474832584488316137110060284174427101798360285738762481595723433168521966859059200000000000000000000 ≤ (778762012976811473271110080625642999986027290739840696661812442298955390361868600684269923013400848809374896281425727062847438138879715735379549101951597520281193774307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54509921087826679505641410041769941466922154999238149985777167753599749844184214188666943235217865984673528950813918311640541402546150839158541046380540028766736351232 rfl
  have hInt115 : (778762012976811473271110080625642999986027290739840696661812442298955390361868600684269923013400848809374896281425727062847438138879715735379549101951597520281193774307 : Int) * 1099511627776 < ((3420564025673 : Int)+1) * 250326519869694343910197336526134717361171562041258991581890565058473474832584488316137110060284174427101798360285738762481595723433168521966859059200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195816598781867664404555926484364775894249407042020841596113397304873724988400274127470166825066308442428269409471820450841054320887017682808318012819459971233263648767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082F02LogY) * q11EdgeS004G007082F02LogP6) / ((1 : Rat) - (q11EdgeS004G007082F02LogY ^ 2))))) + ((q11EdgeS004G007082F02LogK : Rat) * L2.lo))) = N3.frac (3420564025673) 1099511627776 := root129_rdn_cert (3420564025673 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (250326519869694343910197336526134717361171562041258991581890565058473474832584488316137110060284174427101798360285738762481595723433168521966859059200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3420564026357 : Int)-1) * 250326519869694343910197336526134717361171562041258991581890565058473474832584488316137110060284174427101798360285738762481595723433168521966859059200000000000000000000 < (778762013132374280519377866478763473198551233233449754977503583933097396878848758951347974162207252721889700365225131103986214165256516508846657620221453875146375725853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124612269033634368548736913625361984307857466483422920173763475439870439318070064132936737403214068150160296806862441010551992255768368454718999584294644599525556092927 rfl
  have hInt119 : (778762013132374280519377866478763473198551233233449754977503583933097396878848758951347974162207252721889700365225131103986214165256516508846657620221453875146375725853 : Int) * 1099511627776 ≤ (3420564026357 : Int) * 250326519869694343910197336526134717361171562041258991581890565058473474832584488316137110060284174427101798360285738762481595723433168521966859059200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125714250836059975361460422900772733053314095557836071408127089618603035514514424183200372657070106276941501553423297751929603467664800067247859474905355400474443907072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F02LogY) * q11EdgeS004G007082F02LogP6) / ((1 : Rat) - (q11EdgeS004G007082F02LogY ^ 2))))) + ((q11EdgeS004G007082F02LogUp - q11EdgeS004G007082F02LogDown) / q11EdgeS004G007082F02LogDown)) + ((q11EdgeS004G007082F02LogK : Rat) * L2.hi))) = N3.frac (3420564026357) 1099511627776 := root129_rup_cert (3420564026357 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G007082F02LogPositive.lo = N3.frac (3420564025673) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G007082F02LogPositive.hi = N3.frac (3420564026357) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3420564025673 : Int) * 1099511627776 = (3420564025673 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082F02LogY) * q11EdgeS004G007082F02LogP6) / ((1 : Rat) - (q11EdgeS004G007082F02LogY ^ 2))))) + ((q11EdgeS004G007082F02LogK : Rat) * L2.lo))) = q11EdgeS004G007082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3420564026357 : Int) * 1099511627776 = (3420564026357 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G007082F02LogY * q11EdgeS004G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F02LogY) * q11EdgeS004G007082F02LogP6) / ((1 : Rat) - (q11EdgeS004G007082F02LogY ^ 2))))) + ((q11EdgeS004G007082F02LogUp - q11EdgeS004G007082F02LogDown) / q11EdgeS004G007082F02LogDown)) + ((q11EdgeS004G007082F02LogK : Rat) * L2.hi))) = q11EdgeS004G007082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G007082F02LogValue : QI := ⟨((3420564025673 : Rat) / 1099511627776), ((3420564026357 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G007082F02LogValue_exact : logI q11EdgeS004G007082F02LogArgument = q11EdgeS004G007082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G007082F02LogArgument q11EdgeS004G007082F02LogK q11EdgeS004G007082F02LogPositive q11EdgeS004G007082F02LogValue q11EdgeS004G007082F02LogK_exact q11EdgeS004G007082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F02LogArgument = N3.frac (1066587065630670752399201534022171988488281) (47523974624823898854523964213232025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (47523974624823898854523964213232025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47523974624823898854523964213232024999999 rfl
  have hInt7 : (0 : Int) * 47523974624823898854523964213232025000000 < (1066587065630670752399201534022171988488281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1066587065630670752399201534022171988488280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G007082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082F02LogPositive.lo = N3.frac (3420564025673) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G007082F02LogPositive.hi = N3.frac (3420564026357) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G007082F02LogValue.lo = N3.frac (3420564025673) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G007082F02LogValue.hi = N3.frac (3420564026357) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3420564025673 : Int) * 1099511627776 = (3420564025673 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G007082F02LogPositive.lo = q11EdgeS004G007082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3420564026357 : Int) * 1099511627776 = (3420564026357 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G007082F02LogPositive.hi = q11EdgeS004G007082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G007082F02AtanMagnitude : Rat := ((1023576263241750546341 : Rat) / 137399777870000000000)
def q11EdgeS004G007082F02AtanReduced : Rat := ((137399777870000000000 : Rat) / 1023576263241750546341)
def q11EdgeS004G007082F02AtanRatio : Rat := ((-473977151761750546341 : Rat) / 4231704830837002185364)
def q11EdgeS004G007082F02AtanDown : Rat := ((-30788028141 : Rat) / 274877906944)
def q11EdgeS004G007082F02AtanUp : Rat := ((-123152112563 : Rat) / 1099511627776)
def q11EdgeS004G007082F02AtanIndex : Nat := 1
theorem q11EdgeS004G007082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G007082F02AtanArgument = q11EdgeS004G007082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G007082F02AtanArgument = N3.frac (1023576263241750546341) (137399777870000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (0 : Int) * 137399777870000000000 ≤ (1023576263241750546341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1023576263241750546341 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G007082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G007082F02AtanMagnitude = N3.frac (1023576263241750546341) (137399777870000000000) := rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1023576263241750546341 : Int) * 137399777870000000000 = (1023576263241750546341 : Int) * 137399777870000000000 := rfl
  have hBridge11 : q11EdgeS004G007082F02AtanArgument = q11EdgeS004G007082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G007082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G007082F02AtanMagnitude = q11EdgeS004G007082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G007082F02AtanMagnitude = N3.frac (1023576263241750546341) (137399777870000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (1 : Int) * 137399777870000000000 < (1023576263241750546341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 886176485371750546340 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G007082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1023576263241750546341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1023576263241750546341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 137399777870000000000 * (1023576263241750546341 : Int) = (137399777870000000000 : Int) * 1 * (1023576263241750546341 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G007082F02AtanMagnitude) = N3.frac (137399777870000000000) (1023576263241750546341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G007082F02AtanReduced = N3.frac (137399777870000000000) (1023576263241750546341) := rfl
  have hInt14 : (1023576263241750546341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1023576263241750546341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (137399777870000000000 : Int) * 1023576263241750546341 = (137399777870000000000 : Int) * 1023576263241750546341 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G007082F02AtanMagnitude) = q11EdgeS004G007082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G007082F02AtanIndex_exact : atIdx q11EdgeS004G007082F02AtanReduced = q11EdgeS004G007082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G007082F02AtanReduced = N3.frac (137399777870000000000) (1023576263241750546341) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1023576263241750546341 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1023576263241750546340 rfl
  have hInt12 : (1 : Int) * 1023576263241750546341 ≤ (137399777870000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75621959718249453659 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1023576263241750546341 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1023576263241750546340 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (137399777870000000000 : Int) * 8 < (3 : Int) * 1023576263241750546341 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971530566765251639022 rfl
  have hBridge25 : q11EdgeS004G007082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G007082F02AtanIndex]
theorem q11EdgeS004G007082F02AtanRatio_exact : (q11EdgeS004G007082F02AtanReduced - (q11EdgeS004G007082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G007082F02AtanReduced * ((q11EdgeS004G007082F02AtanIndex : Rat) / 4)) = q11EdgeS004G007082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G007082F02AtanReduced = N3.frac (137399777870000000000) (1023576263241750546341) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G007082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G007082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G007082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G007082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1023576263241750546341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4094305052967002185364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((137399777870000000000 : Int) * 4 - (1 : Int) * 1023576263241750546341) * (4094305052967002185364 : Int) = (-473977151761750546341 : Int) * 1023576263241750546341 * 4 := rfl
  have hBridge16 : (q11EdgeS004G007082F02AtanReduced - ((q11EdgeS004G007082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-473977151761750546341) (4094305052967002185364) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1023576263241750546341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1023576263241750546341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137399777870000000000 : Int) * (1 : Int) * (1023576263241750546341 : Int) = (34349944467500000000 : Int) * 1023576263241750546341 * 4 := rfl
  have hBridge22 : (q11EdgeS004G007082F02AtanReduced * ((q11EdgeS004G007082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (34349944467500000000) (1023576263241750546341) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1023576263241750546341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1023576263241750546341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1023576263241750546341 + (34349944467500000000 : Int) * 1) * (1023576263241750546341 : Int) = (1057926207709250546341 : Int) * 1 * 1023576263241750546341 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G007082F02AtanReduced * ((q11EdgeS004G007082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1057926207709250546341) (1023576263241750546341) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4094305052967002185364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1023576263241750546341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4231704830837002185364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1057926207709250546341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-473977151761750546341 : Int) * 1023576263241750546341 * (4231704830837002185364 : Int) = (-473977151761750546341 : Int) * 4094305052967002185364 * (1057926207709250546341 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082F02AtanReduced - ((q11EdgeS004G007082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082F02AtanReduced * ((q11EdgeS004G007082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-473977151761750546341) (4231704830837002185364) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G007082F02AtanRatio = N3.frac (-473977151761750546341) (4231704830837002185364) := rfl
  have hInt35 : (4231704830837002185364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4231704830837002185364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-473977151761750546341 : Int) * 4231704830837002185364 = (-473977151761750546341 : Int) * 4231704830837002185364 := rfl
  have hBridge38 : ((q11EdgeS004G007082F02AtanReduced - ((q11EdgeS004G007082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082F02AtanReduced * ((q11EdgeS004G007082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G007082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G007082F02AtanDown_exact : rdn q11EdgeS004G007082F02AtanRatio = q11EdgeS004G007082F02AtanDown := by
  have hBridge1 : q11EdgeS004G007082F02AtanRatio = N3.frac (-473977151761750546341) (4231704830837002185364) := rfl
  have hInt2 : 0 < (4231704830837002185364 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-123152112564 : Int) * 4231704830837002185364 ≤ (-473977151761750546341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2666542125611090545680 rfl
  have hInt4 : (-473977151761750546341 : Int) * 1099511627776 < ((-123152112564 : Int)+1) * 4231704830837002185364 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565162705225911639683 rfl
  have hBridge5 : (rdn q11EdgeS004G007082F02AtanRatio) = N3.frac (-123152112564) 1099511627776 := root129_rdn_cert (-123152112564 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082F02AtanDown = N3.frac (-30788028141) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-123152112564 : Int) * 274877906944 = (-30788028141 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G007082F02AtanRatio) = q11EdgeS004G007082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G007082F02AtanUp_exact : rup q11EdgeS004G007082F02AtanRatio = q11EdgeS004G007082F02AtanUp := by
  have hBridge1 : q11EdgeS004G007082F02AtanRatio = N3.frac (-473977151761750546341) (4231704830837002185364) := rfl
  have hInt2 : 0 < (4231704830837002185364 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-123152112563 : Int)-1) * 4231704830837002185364 < (-473977151761750546341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2666542125611090545679 rfl
  have hInt4 : (-473977151761750546341 : Int) * 1099511627776 ≤ (-123152112563 : Int) * 4231704830837002185364 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1565162705225911639684 rfl
  have hBridge5 : (rup q11EdgeS004G007082F02AtanRatio) = N3.frac (-123152112563) 1099511627776 := root129_rup_cert (-123152112563 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082F02AtanUp = N3.frac (-123152112563) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-123152112563 : Int) * 1099511627776 = (-123152112563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G007082F02AtanRatio) = q11EdgeS004G007082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G007082F02AtanH0 : Rat := ((944175547590507862761228603768174181314370350538920322085132238377780171163902578259218828698289728340004499472457797 : Rat) / (385 * 2 ^ 380))
def q11EdgeS004G007082F02AtanH1 : Rat := ((12454527051680313881971369162060541421288100611225755210280124812906389513700866716358891436169 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS004G007082F02AtanH2 : Rat := ((32919892456703902277425375718995621332418530373225729691844533750760437 : Rat) / (385 * 2 ^ 228))
def q11EdgeS004G007082F02AtanH3 : Rat := ((62192426382282562326050308762725956263121026935 : Rat) / (77 * 2 ^ 152))
def q11EdgeS004G007082F02AtanH4 : Rat := ((822605376893758486367567 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G007082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082F02AtanP1 : Rat := ((947902676811007915881 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G007082F02AtanP2 : Rat := ((898519484705474124099299434733643172006161 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G007082F02AtanP3 : Rat := ((851709024719166408751938648407054500829261631669878634301742841 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G007082F02AtanP4 : Rat := ((807337264395390748419802725490403220176882611019524568170513167457009535165421957921 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G007082F02AtanP5 : Rat := ((765277154009667324703147491303019627193819689585259160955108080357179846318396832361728739265464689643401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G007082F02AtanP6 : Rat := ((725408262788073616700597772162463585420159575311853787717105058625258745790056206662984957698638013634435462387767130094751281 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G007082F02AtanH6_exact : hsum (-q11EdgeS004G007082F02AtanDown ^ 2) 6 0 = q11EdgeS004G007082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G007082F02AtanDown = N3.frac (-30788028141) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30788028141 : Int) * (-30788028141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947902676811007915881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F02AtanDown ^ 2) = (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) := pow_two q11EdgeS004G007082F02AtanDown
  have hBridge8 : (q11EdgeS004G007082F02AtanDown ^ 2) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F02AtanDown ^ 2)) = N3.frac (-947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G007082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G007082F02AtanH5_exact : hsum (-q11EdgeS004G007082F02AtanDown ^ 2) 5 1 = q11EdgeS004G007082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G007082F02AtanDown = N3.frac (-30788028141) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30788028141 : Int) * (-30788028141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947902676811007915881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F02AtanDown ^ 2) = (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) := pow_two q11EdgeS004G007082F02AtanDown
  have hBridge8 : (q11EdgeS004G007082F02AtanDown ^ 2) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F02AtanDown ^ 2)) = N3.frac (-947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-947902676811007915881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F02AtanDown ^ 2)) * q11EdgeS004G007082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082F02AtanDown ^ 2)) * q11EdgeS004G007082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082F02AtanDown ^ 2)) * q11EdgeS004G007082F02AtanH6)) = q11EdgeS004G007082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F02AtanDown ^ 2) 5 0 q11EdgeS004G007082F02AtanH6 q11EdgeS004G007082F02AtanH5 q11EdgeS004G007082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1e839d8c995f1719 : q11EdgeS004G007082F02AtanH4 = N3.frac (822605376893758486367567) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G007082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F02AtanH4_exact : hsum (-q11EdgeS004G007082F02AtanDown ^ 2) 4 2 = q11EdgeS004G007082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G007082F02AtanDown = N3.frac (-30788028141) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30788028141 : Int) * (-30788028141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947902676811007915881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F02AtanDown ^ 2) = (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) := pow_two q11EdgeS004G007082F02AtanDown
  have hBridge8 : (q11EdgeS004G007082F02AtanDown ^ 2) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F02AtanDown ^ 2)) = N3.frac (-947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F02AtanH4 = N3.frac (822605376893758486367567) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1e839d8c995f1719
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-947902676811007915881 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-947902676811007915881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F02AtanDown ^ 2)) * q11EdgeS004G007082F02AtanH5) = N3.frac (-947902676811007915881) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-947902676811007915881 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822605376893758486367567 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082F02AtanDown ^ 2)) * q11EdgeS004G007082F02AtanH5)) = N3.frac (822605376893758486367567) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822605376893758486367567 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822605376893758486367567 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082F02AtanDown ^ 2)) * q11EdgeS004G007082F02AtanH5)) = q11EdgeS004G007082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F02AtanDown ^ 2) 4 1 q11EdgeS004G007082F02AtanH5 q11EdgeS004G007082F02AtanH4 q11EdgeS004G007082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f3ceac93e03091e8 : q11EdgeS004G007082F02AtanH3 = N3.frac (62192426382282562326050308762725956263121026935) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G007082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F02AtanH3_exact : hsum (-q11EdgeS004G007082F02AtanDown ^ 2) 3 3 = q11EdgeS004G007082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G007082F02AtanDown = N3.frac (-30788028141) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30788028141 : Int) * (-30788028141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947902676811007915881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F02AtanDown ^ 2) = (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) := pow_two q11EdgeS004G007082F02AtanDown
  have hBridge8 : (q11EdgeS004G007082F02AtanDown ^ 2) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F02AtanDown ^ 2)) = N3.frac (-947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F02AtanH3 = N3.frac (62192426382282562326050308762725956263121026935) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f3ceac93e03091e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F02AtanH4 = N3.frac (822605376893758486367567) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1e839d8c995f1719
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-947902676811007915881 : Int) * (822605376893758486367567 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-86638870968524634359181984721689962531403503 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F02AtanDown ^ 2)) * q11EdgeS004G007082F02AtanH4) = N3.frac (-86638870968524634359181984721689962531403503) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-86638870968524634359181984721689962531403503 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62192426382282562326050308762725956263121026935 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082F02AtanDown ^ 2)) * q11EdgeS004G007082F02AtanH4)) = N3.frac (62192426382282562326050308762725956263121026935) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62192426382282562326050308762725956263121026935 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62192426382282562326050308762725956263121026935 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082F02AtanDown ^ 2)) * q11EdgeS004G007082F02AtanH4)) = q11EdgeS004G007082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F02AtanDown ^ 2) 3 2 q11EdgeS004G007082F02AtanH4 q11EdgeS004G007082F02AtanH3 q11EdgeS004G007082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_615d5cffcf4dda7a : q11EdgeS004G007082F02AtanH2 = N3.frac (32919892456703902277425375718995621332418530373225729691844533750760437) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G007082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F02AtanH2_exact : hsum (-q11EdgeS004G007082F02AtanDown ^ 2) 2 4 = q11EdgeS004G007082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G007082F02AtanDown = N3.frac (-30788028141) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30788028141 : Int) * (-30788028141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947902676811007915881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F02AtanDown ^ 2) = (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) := pow_two q11EdgeS004G007082F02AtanDown
  have hBridge8 : (q11EdgeS004G007082F02AtanDown ^ 2) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F02AtanDown ^ 2)) = N3.frac (-947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F02AtanH2 = N3.frac (32919892456703902277425375718995621332418530373225729691844533750760437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_615d5cffcf4dda7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F02AtanH3 = N3.frac (62192426382282562326050308762725956263121026935) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f3ceac93e03091e8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-947902676811007915881 : Int) * (62192426382282562326050308762725956263121026935 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-58952367445137189920877373642512731500486311068851120975022815254735 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F02AtanDown ^ 2)) * q11EdgeS004G007082F02AtanH3) = N3.frac (-58952367445137189920877373642512731500486311068851120975022815254735) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-58952367445137189920877373642512731500486311068851120975022815254735 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32919892456703902277425375718995621332418530373225729691844533750760437 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082F02AtanDown ^ 2)) * q11EdgeS004G007082F02AtanH3)) = N3.frac (32919892456703902277425375718995621332418530373225729691844533750760437) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32919892456703902277425375718995621332418530373225729691844533750760437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32919892456703902277425375718995621332418530373225729691844533750760437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082F02AtanDown ^ 2)) * q11EdgeS004G007082F02AtanH3)) = q11EdgeS004G007082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F02AtanDown ^ 2) 2 3 q11EdgeS004G007082F02AtanH3 q11EdgeS004G007082F02AtanH2 q11EdgeS004G007082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_107b59e7ba86e6e4 : q11EdgeS004G007082F02AtanH1 = N3.frac (12454527051680313881971369162060541421288100611225755210280124812906389513700866716358891436169) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G007082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F02AtanH1_exact : hsum (-q11EdgeS004G007082F02AtanDown ^ 2) 1 5 = q11EdgeS004G007082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G007082F02AtanDown = N3.frac (-30788028141) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30788028141 : Int) * (-30788028141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947902676811007915881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F02AtanDown ^ 2) = (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) := pow_two q11EdgeS004G007082F02AtanDown
  have hBridge8 : (q11EdgeS004G007082F02AtanDown ^ 2) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F02AtanDown ^ 2)) = N3.frac (-947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F02AtanH1 = N3.frac (12454527051680313881971369162060541421288100611225755210280124812906389513700866716358891436169) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_107b59e7ba86e6e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F02AtanH2 = N3.frac (32919892456703902277425375718995621332418530373225729691844533750760437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_615d5cffcf4dda7a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-947902676811007915881 : Int) * (32919892456703902277425375718995621332418530373225729691844533750760437 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-31204854180040136480752092847076016929648231252137364546166785038866430947095797910278799997 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F02AtanDown ^ 2)) * q11EdgeS004G007082F02AtanH2) = N3.frac (-31204854180040136480752092847076016929648231252137364546166785038866430947095797910278799997) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-31204854180040136480752092847076016929648231252137364546166785038866430947095797910278799997 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12454527051680313881971369162060541421288100611225755210280124812906389513700866716358891436169 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082F02AtanDown ^ 2)) * q11EdgeS004G007082F02AtanH2)) = N3.frac (12454527051680313881971369162060541421288100611225755210280124812906389513700866716358891436169) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12454527051680313881971369162060541421288100611225755210280124812906389513700866716358891436169 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12454527051680313881971369162060541421288100611225755210280124812906389513700866716358891436169 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082F02AtanDown ^ 2)) * q11EdgeS004G007082F02AtanH2)) = q11EdgeS004G007082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F02AtanDown ^ 2) 1 4 q11EdgeS004G007082F02AtanH2 q11EdgeS004G007082F02AtanH1 q11EdgeS004G007082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5218f6deef2f70a4 : q11EdgeS004G007082F02AtanH0 = N3.frac (944175547590507862761228603768174181314370350538920322085132238377780171163902578259218828698289728340004499472457797) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G007082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F02AtanH0_exact : hsum (-q11EdgeS004G007082F02AtanDown ^ 2) 0 6 = q11EdgeS004G007082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G007082F02AtanDown = N3.frac (-30788028141) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30788028141 : Int) * (-30788028141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947902676811007915881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F02AtanDown ^ 2) = (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) := pow_two q11EdgeS004G007082F02AtanDown
  have hBridge8 : (q11EdgeS004G007082F02AtanDown ^ 2) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F02AtanDown ^ 2)) = N3.frac (-947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F02AtanH0 = N3.frac (944175547590507862761228603768174181314370350538920322085132238377780171163902578259218828698289728340004499472457797) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5218f6deef2f70a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F02AtanH1 = N3.frac (12454527051680313881971369162060541421288100611225755210280124812906389513700866716358891436169) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_107b59e7ba86e6e4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-947902676811007915881 : Int) * (12454527051680313881971369162060541421288100611225755210280124812906389513700866716358891436169 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-3935226510234293284235798641531525870360875656654488362373571661882508962749052077936953059878554266904986544299963 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F02AtanDown ^ 2)) * q11EdgeS004G007082F02AtanH1) = N3.frac (-3935226510234293284235798641531525870360875656654488362373571661882508962749052077936953059878554266904986544299963) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-3935226510234293284235798641531525870360875656654488362373571661882508962749052077936953059878554266904986544299963 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (944175547590507862761228603768174181314370350538920322085132238377780171163902578259218828698289728340004499472457797 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082F02AtanDown ^ 2)) * q11EdgeS004G007082F02AtanH1)) = N3.frac (944175547590507862761228603768174181314370350538920322085132238377780171163902578259218828698289728340004499472457797) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (944175547590507862761228603768174181314370350538920322085132238377780171163902578259218828698289728340004499472457797 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (944175547590507862761228603768174181314370350538920322085132238377780171163902578259218828698289728340004499472457797 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082F02AtanDown ^ 2)) * q11EdgeS004G007082F02AtanH1)) = q11EdgeS004G007082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F02AtanDown ^ 2) 0 5 q11EdgeS004G007082F02AtanH1 q11EdgeS004G007082F02AtanH0 q11EdgeS004G007082F02AtanH1_exact hBridge33
theorem q11EdgeS004G007082F02AtanP0_exact : (q11EdgeS004G007082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G007082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G007082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ba5d4ec3517be585 : q11EdgeS004G007082F02AtanP1 = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G007082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F02AtanP1_exact : (q11EdgeS004G007082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G007082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G007082F02AtanP1 = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ba5d4ec3517be585
  have hBridge2 : q11EdgeS004G007082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082F02AtanDown = N3.frac (-30788028141) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30788028141 : Int) * (-30788028141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947902676811007915881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F02AtanDown ^ 2) = (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) := pow_two q11EdgeS004G007082F02AtanDown
  have hBridge10 : (q11EdgeS004G007082F02AtanDown ^ 2) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (947902676811007915881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947902676811007915881 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F02AtanP0 * (q11EdgeS004G007082F02AtanDown ^ 2)) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (947902676811007915881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (947902676811007915881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F02AtanP0 * (q11EdgeS004G007082F02AtanDown ^ 2)) = q11EdgeS004G007082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F02AtanDown ^ 2) 0 q11EdgeS004G007082F02AtanP0 q11EdgeS004G007082F02AtanP1 q11EdgeS004G007082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_905843be9f4b7140 : q11EdgeS004G007082F02AtanP2 = N3.frac (898519484705474124099299434733643172006161) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G007082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F02AtanP2_exact : (q11EdgeS004G007082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G007082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G007082F02AtanP2 = N3.frac (898519484705474124099299434733643172006161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_905843be9f4b7140
  have hBridge2 : q11EdgeS004G007082F02AtanP1 = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ba5d4ec3517be585
  have hBridge3 : q11EdgeS004G007082F02AtanDown = N3.frac (-30788028141) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30788028141 : Int) * (-30788028141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947902676811007915881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F02AtanDown ^ 2) = (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) := pow_two q11EdgeS004G007082F02AtanDown
  have hBridge10 : (q11EdgeS004G007082F02AtanDown ^ 2) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (947902676811007915881 : Int) * (947902676811007915881 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (898519484705474124099299434733643172006161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F02AtanP1 * (q11EdgeS004G007082F02AtanDown ^ 2)) = N3.frac (898519484705474124099299434733643172006161) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (898519484705474124099299434733643172006161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (898519484705474124099299434733643172006161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F02AtanP1 * (q11EdgeS004G007082F02AtanDown ^ 2)) = q11EdgeS004G007082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F02AtanDown ^ 2) 1 q11EdgeS004G007082F02AtanP1 q11EdgeS004G007082F02AtanP2 q11EdgeS004G007082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_98f804615ee3fba4 : q11EdgeS004G007082F02AtanP3 = N3.frac (851709024719166408751938648407054500829261631669878634301742841) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G007082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F02AtanP3_exact : (q11EdgeS004G007082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G007082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G007082F02AtanP3 = N3.frac (851709024719166408751938648407054500829261631669878634301742841) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_98f804615ee3fba4
  have hBridge2 : q11EdgeS004G007082F02AtanP2 = N3.frac (898519484705474124099299434733643172006161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_905843be9f4b7140
  have hBridge3 : q11EdgeS004G007082F02AtanDown = N3.frac (-30788028141) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30788028141 : Int) * (-30788028141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947902676811007915881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F02AtanDown ^ 2) = (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) := pow_two q11EdgeS004G007082F02AtanDown
  have hBridge10 : (q11EdgeS004G007082F02AtanDown ^ 2) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (898519484705474124099299434733643172006161 : Int) * (947902676811007915881 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (851709024719166408751938648407054500829261631669878634301742841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F02AtanP2 * (q11EdgeS004G007082F02AtanDown ^ 2)) = N3.frac (851709024719166408751938648407054500829261631669878634301742841) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (851709024719166408751938648407054500829261631669878634301742841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (851709024719166408751938648407054500829261631669878634301742841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F02AtanP2 * (q11EdgeS004G007082F02AtanDown ^ 2)) = q11EdgeS004G007082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F02AtanDown ^ 2) 2 q11EdgeS004G007082F02AtanP2 q11EdgeS004G007082F02AtanP3 q11EdgeS004G007082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_098f0b938509e398 : q11EdgeS004G007082F02AtanP4 = N3.frac (807337264395390748419802725490403220176882611019524568170513167457009535165421957921) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G007082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F02AtanP4_exact : (q11EdgeS004G007082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G007082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G007082F02AtanP4 = N3.frac (807337264395390748419802725490403220176882611019524568170513167457009535165421957921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_098f0b938509e398
  have hBridge2 : q11EdgeS004G007082F02AtanP3 = N3.frac (851709024719166408751938648407054500829261631669878634301742841) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_98f804615ee3fba4
  have hBridge3 : q11EdgeS004G007082F02AtanDown = N3.frac (-30788028141) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30788028141 : Int) * (-30788028141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947902676811007915881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F02AtanDown ^ 2) = (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) := pow_two q11EdgeS004G007082F02AtanDown
  have hBridge10 : (q11EdgeS004G007082F02AtanDown ^ 2) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (851709024719166408751938648407054500829261631669878634301742841 : Int) * (947902676811007915881 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (807337264395390748419802725490403220176882611019524568170513167457009535165421957921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F02AtanP3 * (q11EdgeS004G007082F02AtanDown ^ 2)) = N3.frac (807337264395390748419802725490403220176882611019524568170513167457009535165421957921) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (807337264395390748419802725490403220176882611019524568170513167457009535165421957921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (807337264395390748419802725490403220176882611019524568170513167457009535165421957921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F02AtanP3 * (q11EdgeS004G007082F02AtanDown ^ 2)) = q11EdgeS004G007082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F02AtanDown ^ 2) 3 q11EdgeS004G007082F02AtanP3 q11EdgeS004G007082F02AtanP4 q11EdgeS004G007082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_99c3c3cb69aca68c : q11EdgeS004G007082F02AtanP5 = N3.frac (765277154009667324703147491303019627193819689585259160955108080357179846318396832361728739265464689643401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G007082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F02AtanP5_exact : (q11EdgeS004G007082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G007082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G007082F02AtanP5 = N3.frac (765277154009667324703147491303019627193819689585259160955108080357179846318396832361728739265464689643401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_99c3c3cb69aca68c
  have hBridge2 : q11EdgeS004G007082F02AtanP4 = N3.frac (807337264395390748419802725490403220176882611019524568170513167457009535165421957921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_098f0b938509e398
  have hBridge3 : q11EdgeS004G007082F02AtanDown = N3.frac (-30788028141) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30788028141 : Int) * (-30788028141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947902676811007915881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F02AtanDown ^ 2) = (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) := pow_two q11EdgeS004G007082F02AtanDown
  have hBridge10 : (q11EdgeS004G007082F02AtanDown ^ 2) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (807337264395390748419802725490403220176882611019524568170513167457009535165421957921 : Int) * (947902676811007915881 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (765277154009667324703147491303019627193819689585259160955108080357179846318396832361728739265464689643401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F02AtanP4 * (q11EdgeS004G007082F02AtanDown ^ 2)) = N3.frac (765277154009667324703147491303019627193819689585259160955108080357179846318396832361728739265464689643401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (765277154009667324703147491303019627193819689585259160955108080357179846318396832361728739265464689643401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (765277154009667324703147491303019627193819689585259160955108080357179846318396832361728739265464689643401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F02AtanP4 * (q11EdgeS004G007082F02AtanDown ^ 2)) = q11EdgeS004G007082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F02AtanDown ^ 2) 4 q11EdgeS004G007082F02AtanP4 q11EdgeS004G007082F02AtanP5 q11EdgeS004G007082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_48f025434b2534d5 : q11EdgeS004G007082F02AtanP6 = N3.frac (725408262788073616700597772162463585420159575311853787717105058625258745790056206662984957698638013634435462387767130094751281) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G007082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F02AtanP6_exact : (q11EdgeS004G007082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G007082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G007082F02AtanP6 = N3.frac (725408262788073616700597772162463585420159575311853787717105058625258745790056206662984957698638013634435462387767130094751281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_48f025434b2534d5
  have hBridge2 : q11EdgeS004G007082F02AtanP5 = N3.frac (765277154009667324703147491303019627193819689585259160955108080357179846318396832361728739265464689643401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_99c3c3cb69aca68c
  have hBridge3 : q11EdgeS004G007082F02AtanDown = N3.frac (-30788028141) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30788028141 : Int) * (-30788028141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947902676811007915881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F02AtanDown ^ 2) = (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanDown) := pow_two q11EdgeS004G007082F02AtanDown
  have hBridge10 : (q11EdgeS004G007082F02AtanDown ^ 2) = N3.frac (947902676811007915881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (765277154009667324703147491303019627193819689585259160955108080357179846318396832361728739265464689643401 : Int) * (947902676811007915881 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (725408262788073616700597772162463585420159575311853787717105058625258745790056206662984957698638013634435462387767130094751281 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F02AtanP5 * (q11EdgeS004G007082F02AtanDown ^ 2)) = N3.frac (725408262788073616700597772162463585420159575311853787717105058625258745790056206662984957698638013634435462387767130094751281) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (725408262788073616700597772162463585420159575311853787717105058625258745790056206662984957698638013634435462387767130094751281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (725408262788073616700597772162463585420159575311853787717105058625258745790056206662984957698638013634435462387767130094751281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F02AtanP5 * (q11EdgeS004G007082F02AtanDown ^ 2)) = q11EdgeS004G007082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F02AtanDown ^ 2) 5 q11EdgeS004G007082F02AtanP5 q11EdgeS004G007082F02AtanP6 q11EdgeS004G007082F02AtanP5_exact hBridge19
def q11EdgeS004G007082F02AtanSeries : QI := ⟨((-2196414459560204475878057133552801922580115178783508334486504443781222982795246293109165532229991540699005624695231718863716680977552628369400337228817 : Rat) / (385 * 2 ^ 494)), ((-2196414459540972316226298494162341861502119202966673934794451448951604296100293333419292270926779731418100972858577223228181740082443855167149400955887 : Rat) / (385 * 2 ^ 494))⟩
def q11EdgeS004G007082F02AtanShifted : QI := ⟨((250585606349561314251717870040242237269669514507059799243284574396925037657182716633121796339366701922819630769053556015268528910512358899102009810721787729961657023 : Rat) / (36716461181640625 * 2 ^ 494)), ((250585606351395435926364402112472625715675542144235497713606179072797297745476155445595081160038312756878773371492533259288661577435736919062468698846986440896568641 : Rat) / (36716461181640625 * 2 ^ 494))⟩
def q11EdgeS004G007082F02AtanPositive : QI := ⟨((2699255010938068361511088540258055007637683221507215812558256852349252420558171361261551945984522051754230647259919863621291812522581924727723401365504172860616319679 : Rat) / (36716461181640625 * 2 ^ 494)), ((2699255010939902483195124706641782716467141709562128769057587912376109164186158358116648419238362488867557898062979500309816112130768908605611574867977230867199057217 : Rat) / (36716461181640625 * 2 ^ 494))⟩
def q11EdgeS004G007082F02AtanValue : QI := ⟨((1580392895187 : Rat) / 1099511627776), ((1580392895189 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_00225d547dc6978e : q11EdgeS004G007082F02AtanSeries.lo = N3.frac (-2196414459560204475878057133552801922580115178783508334486504443781222982795246293109165532229991540699005624695231718863716680977552628369400337228817) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d6c5b4f2f58f8ad : q11EdgeS004G007082F02AtanSeries.hi = N3.frac (-2196414459540972316226298494162341861502119202966673934794451448951604296100293333419292270926779731418100972858577223228181740082443855167149400955887) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F02AtanSeries_exact : atser q11EdgeS004G007082F02AtanRatio = q11EdgeS004G007082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G007082F02AtanRatio q11EdgeS004G007082F02AtanDown q11EdgeS004G007082F02AtanUp q11EdgeS004G007082F02AtanH0 q11EdgeS004G007082F02AtanP6 q11EdgeS004G007082F02AtanSeries
    q11EdgeS004G007082F02AtanDown_exact q11EdgeS004G007082F02AtanUp_exact q11EdgeS004G007082F02AtanH0_exact q11EdgeS004G007082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F02AtanDown = N3.frac (-30788028141) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G007082F02AtanUp = N3.frac (-123152112563) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082F02AtanH0 = N3.frac (944175547590507862761228603768174181314370350538920322085132238377780171163902578259218828698289728340004499472457797) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5218f6deef2f70a4
  have hBridge7 : q11EdgeS004G007082F02AtanP6 = N3.frac (725408262788073616700597772162463585420159575311853787717105058625258745790056206662984957698638013634435462387767130094751281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_48f025434b2534d5
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-30788028141 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30788028140 rfl
  have hBridge11 : q11EdgeS004G007082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-30788028141 : Int) * (944175547590507862761228603768174181314370350538920322085132238377780171163902578259218828698289728340004499472457797 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-29069303329260640823174472216548685334496470720088313392113835152881416098906029302827284090640002554703303745824650308470865377 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanH0) = N3.frac (-29069303329260640823174472216548685334496470720088313392113835152881416098906029302827284090640002554703303745824650308470865377) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G007082F02AtanDown) = N3.frac (30788028141) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-30788028141) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (30788028141 : Int) * (725408262788073616700597772162463585420159575311853787717105058625258745790056206662984957698638013634435462387767130094751281 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (22333890008433133630157651780859835291803630313411963267111670692007921038790615768711692580685361761149340702642921455512010435823798621 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G007082F02AtanDown) * q11EdgeS004G007082F02AtanP6) = N3.frac (22333890008433133630157651780859835291803630313411963267111670692007921038790615768711692580685361761149340702642921455512010435823798621) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (22333890008433133630157651780859835291803630313411963267111670692007921038790615768711692580685361761149340702642921455512010435823798621 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1717991539110241048473665521604602714754125408723997174393205437846763156830047366823976352360412443165333900203301650424000802755676817 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G007082F02AtanDown) * q11EdgeS004G007082F02AtanP6) / (13 : Rat)) = N3.frac (1717991539110241048473665521604602714754125408723997174393205437846763156830047366823976352360412443165333900203301650424000802755676817) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-29069303329260640823174472216548685334496470720088313392113835152881416098906029302827284090640002554703303745824650308470865377 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (1717991539110241048473665521604602714754125408723997174393205437846763156830047366823976352360412443165333900203301650424000802755676817 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (-2196414459560204475878057133552801922580115178783508334486504443781222982795246293109165532229991540699005624695231718863716680977552628369400337228817 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanH0) - (((-q11EdgeS004G007082F02AtanDown) * q11EdgeS004G007082F02AtanP6) / (13 : Rat))) = N3.frac (-2196414459560204475878057133552801922580115178783508334486504443781222982795246293109165532229991540699005624695231718863716680977552628369400337228817) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-29069303329260640823174472216548685334496470720088313392113835152881416098906029302827284090640002554703303745824650308470865377 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (1717991539110241048473665521604602714754125408723997174393205437846763156830047366823976352360412443165333900203301650424000802755676817 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (-2196414459558881622392942247945477200128479634693147657921786965956940214608104285478406395757537078907688107113994411760560138706726147751278466079727 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanH0) + (((-q11EdgeS004G007082F02AtanDown) * q11EdgeS004G007082F02AtanP6) / (13 : Rat))) = N3.frac (-2196414459558881622392942247945477200128479634693147657921786965956940214608104285478406395757537078907688107113994411760560138706726147751278466079727) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-123152112563 : Int) * 274877906944 - (-30788028141 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G007082F02AtanUp - q11EdgeS004G007082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-2196414459558881622392942247945477200128479634693147657921786965956940214608104285478406395757537078907688107113994411760560138706726147751278466079727 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 494 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (-2196414459540972316226298494162341861502119202966673934794451448951604296100293333419292270926779731418100972858577223228181740082443855167149400955887 : Int) * ((385 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanH0) + (((-q11EdgeS004G007082F02AtanDown) * q11EdgeS004G007082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G007082F02AtanUp - q11EdgeS004G007082F02AtanDown)) = N3.frac (-2196414459540972316226298494162341861502119202966673934794451448951604296100293333419292270926779731418100972858577223228181740082443855167149400955887) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G007082F02AtanSeries.lo = N3.frac (-2196414459560204475878057133552801922580115178783508334486504443781222982795246293109165532229991540699005624695231718863716680977552628369400337228817) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_00225d547dc6978e
  have hBridge53 : q11EdgeS004G007082F02AtanSeries.hi = N3.frac (-2196414459540972316226298494162341861502119202966673934794451448951604296100293333419292270926779731418100972858577223228181740082443855167149400955887) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d6c5b4f2f58f8ad
  have hInt54 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-2196414459560204475878057133552801922580115178783508334486504443781222982795246293109165532229991540699005624695231718863716680977552628369400337228817 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (-2196414459560204475878057133552801922580115178783508334486504443781222982795246293109165532229991540699005624695231718863716680977552628369400337228817 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanH0) - (((-q11EdgeS004G007082F02AtanDown) * q11EdgeS004G007082F02AtanP6) / (13 : Rat))) = q11EdgeS004G007082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-2196414459540972316226298494162341861502119202966673934794451448951604296100293333419292270926779731418100972858577223228181740082443855167149400955887 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (-2196414459540972316226298494162341861502119202966673934794451448951604296100293333419292270926779731418100972858577223228181740082443855167149400955887 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G007082F02AtanDown * q11EdgeS004G007082F02AtanH0) + (((-q11EdgeS004G007082F02AtanDown) * q11EdgeS004G007082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G007082F02AtanUp - q11EdgeS004G007082F02AtanDown)) = q11EdgeS004G007082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_785e7808e6ad44b2 : q11EdgeS004G007082F02AtanShifted.lo = N3.frac (250585606349561314251717870040242237269669514507059799243284574396925037657182716633121796339366701922819630769053556015268528910512358899102009810721787729961657023) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96536dddc9f80a0e : q11EdgeS004G007082F02AtanShifted.hi = N3.frac (250585606351395435926364402112472625715675542144235497713606179072797297745476155445595081160038312756878773371492533259288661577435736919062468698846986440896568641) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F02AtanShifted_exact : atanS q11EdgeS004G007082F02AtanReduced = q11EdgeS004G007082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G007082F02AtanReduced q11EdgeS004G007082F02AtanRatio q11EdgeS004G007082F02AtanIndex q11EdgeS004G007082F02AtanSeries q11EdgeS004G007082F02AtanShifted
    q11EdgeS004G007082F02AtanIndex_exact q11EdgeS004G007082F02AtanRatio_exact q11EdgeS004G007082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G007082F02AtanSeries.lo = N3.frac (-2196414459560204475878057133552801922580115178783508334486504443781222982795246293109165532229991540699005624695231718863716680977552628369400337228817) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_00225d547dc6978e
  have hBridge9 : q11EdgeS004G007082F02AtanSeries.hi = N3.frac (-2196414459540972316226298494162341861502119202966673934794451448951604296100293333419292270926779731418100972858577223228181740082443855167149400955887) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d6c5b4f2f58f8ad
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (-2196414459560204475878057133552801922580115178783508334486504443781222982795246293109165532229991540699005624695231718863716680977552628369400337228817 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (250585606349561314251717870040242237269669514507059799243284574396925037657182716633121796339366701922819630769053556015268528910512358899102009810721787729961657023 : Int) * 1000000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G007082F02AtanSeries.lo) = N3.frac (250585606349561314251717870040242237269669514507059799243284574396925037657182716633121796339366701922819630769053556015268528910512358899102009810721787729961657023) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (-2196414459540972316226298494162341861502119202966673934794451448951604296100293333419292270926779731418100972858577223228181740082443855167149400955887 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (250585606351395435926364402112472625715675542144235497713606179072797297745476155445595081160038312756878773371492533259288661577435736919062468698846986440896568641 : Int) * 1000000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G007082F02AtanSeries.hi) = N3.frac (250585606351395435926364402112472625715675542144235497713606179072797297745476155445595081160038312756878773371492533259288661577435736919062468698846986440896568641) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G007082F02AtanShifted.lo = N3.frac (250585606349561314251717870040242237269669514507059799243284574396925037657182716633121796339366701922819630769053556015268528910512358899102009810721787729961657023) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_785e7808e6ad44b2
  have hBridge21 : q11EdgeS004G007082F02AtanShifted.hi = N3.frac (250585606351395435926364402112472625715675542144235497713606179072797297745476155445595081160038312756878773371492533259288661577435736919062468698846986440896568641) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_96536dddc9f80a0e
  have hInt22 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (250585606349561314251717870040242237269669514507059799243284574396925037657182716633121796339366701922819630769053556015268528910512358899102009810721787729961657023 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (250585606349561314251717870040242237269669514507059799243284574396925037657182716633121796339366701922819630769053556015268528910512358899102009810721787729961657023 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G007082F02AtanSeries.lo) = q11EdgeS004G007082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (250585606351395435926364402112472625715675542144235497713606179072797297745476155445595081160038312756878773371492533259288661577435736919062468698846986440896568641 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (250585606351395435926364402112472625715675542144235497713606179072797297745476155445595081160038312756878773371492533259288661577435736919062468698846986440896568641 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G007082F02AtanSeries.hi) = q11EdgeS004G007082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G007082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9b35d70b85f17ed3 : q11EdgeS004G007082F02AtanPositive.lo = N3.frac (2699255010938068361511088540258055007637683221507215812558256852349252420558171361261551945984522051754230647259919863621291812522581924727723401365504172860616319679) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74fede723cd74d84 : q11EdgeS004G007082F02AtanPositive.hi = N3.frac (2699255010939902483195124706641782716467141709562128769057587912376109164186158358116648419238362488867557898062979500309816112130768908605611574867977230867199057217) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F02AtanPositive_exact : atanP q11EdgeS004G007082F02AtanMagnitude = q11EdgeS004G007082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G007082F02AtanMagnitude q11EdgeS004G007082F02AtanReduced q11EdgeS004G007082F02AtanShifted q11EdgeS004G007082F02AtanPositive
    q11EdgeS004G007082F02AtanReduced_exact q11EdgeS004G007082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F02AtanMagnitude = N3.frac (1023576263241750546341) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (1 : Int) * 137399777870000000000 < (1023576263241750546341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 886176485371750546340 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G007082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G007082F02AtanShifted.lo = N3.frac (250585606349561314251717870040242237269669514507059799243284574396925037657182716633121796339366701922819630769053556015268528910512358899102009810721787729961657023) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_785e7808e6ad44b2
  have hBridge24 : q11EdgeS004G007082F02AtanShifted.hi = N3.frac (250585606351395435926364402112472625715675542144235497713606179072797297745476155445595081160038312756878773371492533259288661577435736919062468698846986440896568641) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_96536dddc9f80a0e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) - (250585606351395435926364402112472625715675542144235497713606179072797297745476155445595081160038312756878773371492533259288661577435736919062468698846986440896568641 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (2699255010938068361511088540258055007637683221507215812558256852349252420558171361261551945984522051754230647259919863621291812522581924727723401365504172860616319679 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082F02AtanShifted.hi) = N3.frac (2699255010938068361511088540258055007637683221507215812558256852349252420558171361261551945984522051754230647259919863621291812522581924727723401365504172860616319679) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) - (250585606349561314251717870040242237269669514507059799243284574396925037657182716633121796339366701922819630769053556015268528910512358899102009810721787729961657023 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (2699255010939902483195124706641782716467141709562128769057587912376109164186158358116648419238362488867557898062979500309816112130768908605611574867977230867199057217 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082F02AtanShifted.lo) = N3.frac (2699255010939902483195124706641782716467141709562128769057587912376109164186158358116648419238362488867557898062979500309816112130768908605611574867977230867199057217) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G007082F02AtanPositive.lo = N3.frac (2699255010938068361511088540258055007637683221507215812558256852349252420558171361261551945984522051754230647259919863621291812522581924727723401365504172860616319679) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9b35d70b85f17ed3
  have hBridge46 : q11EdgeS004G007082F02AtanPositive.hi = N3.frac (2699255010939902483195124706641782716467141709562128769057587912376109164186158358116648419238362488867557898062979500309816112130768908605611574867977230867199057217) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_74fede723cd74d84
  have hInt47 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (2699255010938068361511088540258055007637683221507215812558256852349252420558171361261551945984522051754230647259919863621291812522581924727723401365504172860616319679 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (2699255010938068361511088540258055007637683221507215812558256852349252420558171361261551945984522051754230647259919863621291812522581924727723401365504172860616319679 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082F02AtanShifted.hi) = q11EdgeS004G007082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (2699255010939902483195124706641782716467141709562128769057587912376109164186158358116648419238362488867557898062979500309816112130768908605611574867977230867199057217 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (2699255010939902483195124706641782716467141709562128769057587912376109164186158358116648419238362488867557898062979500309816112130768908605611574867977230867199057217 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082F02AtanShifted.lo) = q11EdgeS004G007082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G007082F02AtanValue_exact : atanI q11EdgeS004G007082F02AtanArgument = q11EdgeS004G007082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G007082F02AtanArgument q11EdgeS004G007082F02AtanMagnitude q11EdgeS004G007082F02AtanPositive q11EdgeS004G007082F02AtanValue
    q11EdgeS004G007082F02AtanMagnitude_exact q11EdgeS004G007082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F02AtanArgument = N3.frac (1023576263241750546341) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (0 : Int) * 137399777870000000000 ≤ (1023576263241750546341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1023576263241750546341 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G007082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082F02AtanPositive.lo = N3.frac (2699255010938068361511088540258055007637683221507215812558256852349252420558171361261551945984522051754230647259919863621291812522581924727723401365504172860616319679) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9b35d70b85f17ed3
  have hBridge10 : q11EdgeS004G007082F02AtanPositive.hi = N3.frac (2699255010939902483195124706641782716467141709562128769057587912376109164186158358116648419238362488867557898062979500309816112130768908605611574867977230867199057217) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_74fede723cd74d84
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1580392895187 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) ≤ (2699255010938068361511088540258055007637683221507215812558256852349252420558171361261551945984522051754230647259919863621291812522581924727723401365504172860616319679 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 151516530833602739532835754434316128766991793605888604734715385276795069199826098370066060642345665467715820435707691504568378778623739876504828896732012847671803904 rfl
  have hInt13 : (2699255010938068361511088540258055007637683221507215812558256852349252420558171361261551945984522051754230647259919863621291812522581924727723401365504172860616319679 : Int) * 1099511627776 < ((1580392895187 : Int)+1) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1726410331465861337157656329113135477034899276591008103203996223247842617433939157483555579481786223433117567817013480080974544090948119253060355103267987152328196095 rfl
  have hBridge14 : (rdn q11EdgeS004G007082F02AtanPositive.lo) = N3.frac (1580392895187) 1099511627776 := root129_rdn_cert (1580392895187 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1580392895189 : Int)-1) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) < (2699255010939902483195124706641782716467141709562128769057587912376109164186158358116648419238362488867557898062979500309816112130768908605611574867977230867199057217 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 290227786888002317069568244719734304842297597981164362040828239922856084874976951363390674364021890417986768785509481447015115661746341750602815298987486476230459391 rfl
  have hInt17 : (2699255010939902483195124706641782716467141709562128769057587912376109164186158358116648419238362488867557898062979500309816112130768908605611574867977230867199057217 : Int) * 1099511627776 ≤ (1580392895189 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1587699075411461759620923838827717300959593472215732345897883368601781601758788304490230965760109998482846619467211690138527807207825517378962368701012513523769540608 rfl
  have hBridge18 : (rup q11EdgeS004G007082F02AtanPositive.hi) = N3.frac (1580392895189) 1099511627776 := root129_rup_cert (1580392895189 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G007082F02AtanValue.lo = N3.frac (1580392895187) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G007082F02AtanValue.hi = N3.frac (1580392895189) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1580392895187 : Int) * 1099511627776 = (1580392895187 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G007082F02AtanPositive.lo) = q11EdgeS004G007082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1580392895189 : Int) * 1099511627776 = (1580392895189 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G007082F02AtanPositive.hi) = q11EdgeS004G007082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G007082F02 : EV := ⟨⟨((1931917261605 : Rat) / 549755813888), ((1931917262409 : Rat) / 549755813888)⟩, ⟨((3420564025673 : Rat) / 2199023255552), ((3420564026357 : Rat) / 2199023255552)⟩, ⟨((1580392895187 : Rat) / 1099511627776), ((1580392895189 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G007082F02AtU_exact : edge q11EdgeS004G007082F02U q11EdgeS004G007082Y = q11EdgeS004G007082F02 := by
  refine q11Edge082_exact q11EdgeS004G007082F02U q11EdgeS004G007082Y q11EdgeS004G007082F02LogArgument q11EdgeS004G007082F02AtanArgument q11EdgeS004G007082F02LogValue q11EdgeS004G007082F02AtanValue q11EdgeS004G007082F02
    q11EdgeS004G007082F02LogArgument_exact q11EdgeS004G007082F02AtanArgument_exact q11EdgeS004G007082F02LogValue_exact q11EdgeS004G007082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F02U = N3.frac (1023576263241750546341) (217999941800047045000) := rfl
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
  have hInt18 : (0 : Int) * 217999941800047045000 ≤ (1023576263241750546341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1023576263241750546341 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G007082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43599988360009409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43599988360009408 rfl
  have hInt22 : (0 : Int) * 43599988360009409 ≤ (27479955574000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27479955574000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G007082F02LogValue.lo = N3.frac (3420564025673) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G007082F02LogValue.hi = N3.frac (3420564026357) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3420564025673 : Int) * (2199023255552 : Int) = (3420564025673 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F02LogValue.lo) = N3.frac (3420564025673) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3420564026357 : Int) * (2199023255552 : Int) = (3420564026357 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F02LogValue.hi) = N3.frac (3420564026357) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G007082F02AtanValue.lo = N3.frac (1580392895187) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G007082F02AtanValue.hi = N3.frac (1580392895189) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3420564025673 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1221540770121 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F02LogValue.lo) - (1 : Rat)) = N3.frac (1221540770121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1023576263241750546341 : Int) * (1221540770121 : Int) * (479386941727285979922657443840000 : Int) = (1250340136877903386377557638677261 : Int) * 217999941800047045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F02LogValue.lo) - (1 : Rat))) = N3.frac (1250340136877903386377557638677261) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27479955574000000 : Int) * (1580392895187 : Int) * (374521048224442171814576128 : Int) = (339290051165656237674515625 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G007082Y * q11EdgeS004G007082F02AtanValue.lo) = N3.frac (339290051165656237674515625) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1250340136877903386377557638677261 : Int) * 374521048224442171814576128 + (339290051165656237674515625 : Int) * 479386941727285979922657443840000) * (479386941727285979922657443840000 : Int) = (1684631402369943370600937638677261 : Int) * 479386941727285979922657443840000 * 374521048224442171814576128 := rfl
  have hBridge57 : ((q11EdgeS004G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F02AtanValue.lo)) = N3.frac (1684631402369943370600937638677261) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3420564026357 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1221540770805 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F02LogValue.hi) - (1 : Rat)) = N3.frac (1221540770805) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (95877388345457195984531488768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1023576263241750546341 : Int) * (1221540770805 : Int) * (95877388345457195984531488768000 : Int) = (250068027515605910086983002474901 : Int) * 217999941800047045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F02LogValue.hi) - (1 : Rat))) = N3.frac (250068027515605910086983002474901) (95877388345457195984531488768000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27479955574000000 : Int) * (1580392895189 : Int) * (374521048224442171814576128 : Int) = (339290051166085611980359375 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G007082Y * q11EdgeS004G007082F02AtanValue.hi) = N3.frac (339290051166085611980359375) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (95877388345457195984531488768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (95877388345457195984531488768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((250068027515605910086983002474901 : Int) * 374521048224442171814576128 + (339290051166085611980359375 : Int) * 95877388345457195984531488768000) * (95877388345457195984531488768000 : Int) = (336926280614123826753955002474901 : Int) * 95877388345457195984531488768000 * 374521048224442171814576128 := rfl
  have hBridge77 : ((q11EdgeS004G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F02AtanValue.hi)) = N3.frac (336926280614123826753955002474901) (95877388345457195984531488768000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (479386941727285979922657443840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3863834523210 : Int) * 479386941727285979922657443840000 ≤ (1684631402369943370600937638677261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 393981464598209218217226100801536 rfl
  have hInt80 : (1684631402369943370600937638677261 : Int) * 1099511627776 < ((3863834523210 : Int)+1) * 479386941727285979922657443840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85405477129076761705431343038463 rfl
  have hBridge81 : (rdn ((q11EdgeS004G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F02AtanValue.lo))) = N3.frac (3863834523210) 1099511627776 := root129_rdn_cert (3863834523210 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (95877388345457195984531488768000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3863834524818 : Int)-1) * 95877388345457195984531488768000 < (336926280614123826753955002474901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84063002761817630757654338994175 rfl
  have hInt84 : (336926280614123826753955002474901 : Int) * 1099511627776 ≤ (3863834524818 : Int) * 95877388345457195984531488768000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11814385583639565226877149773824 rfl
  have hBridge85 : (rup ((q11EdgeS004G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F02AtanValue.hi))) = N3.frac (3863834524818) 1099511627776 := root129_rup_cert (3863834524818 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G007082F02.g.lo = N3.frac (1931917261605) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3863834523210 : Int) * 549755813888 = (1931917261605 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F02AtanValue.lo))) = q11EdgeS004G007082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G007082F02.g.hi = N3.frac (1931917262409) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3863834524818 : Int) * 549755813888 = (1931917262409 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F02AtanValue.hi))) = q11EdgeS004G007082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G007082F02.l.lo = N3.frac (3420564025673) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3420564025673 : Int) * 2199023255552 = (3420564025673 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F02LogValue.lo) = q11EdgeS004G007082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G007082F02.l.hi = N3.frac (3420564026357) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3420564026357 : Int) * 2199023255552 = (3420564026357 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F02LogValue.hi) = q11EdgeS004G007082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G007082F02.a.lo = N3.frac (1580392895187) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1580392895187 : Int) * 1099511627776 = (1580392895187 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G007082F02AtanValue.lo = q11EdgeS004G007082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G007082F02.a.hi = N3.frac (1580392895189) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1580392895189 : Int) * 1099511627776 = (1580392895189 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G007082F02AtanValue.hi = q11EdgeS004G007082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G007082F02_exact : edge (q11EdgeS004G007082X + frequencyEdge 2) q11EdgeS004G007082Y = q11EdgeS004G007082F02 := by
  rw [q11EdgeS004G007082F02U_exact]
  exact q11EdgeS004G007082F02AtU_exact

end Li2Lean.P0.Q11Data
end
