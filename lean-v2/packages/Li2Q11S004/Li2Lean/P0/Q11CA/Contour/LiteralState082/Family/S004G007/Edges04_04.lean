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
def q11EdgeS004G007082P04U : Rat := ((315076452391597650091 : Rat) / 217999941800047045000)
def q11EdgeS004G007082P04LogArgument : Rat := ((118151869810400042294668233820793272308281 : Rat) / 47523974624823898854523964213232025000000)
def q11EdgeS004G007082P04AtanArgument : Rat := ((315076452391597650091 : Rat) / 137399777870000000000)
theorem q11EdgeS004G007082P04U_exact : q11EdgeS004G007082X - pinnedEdge 4 = q11EdgeS004G007082P04U := by
  have hBridge1 : q11EdgeS004G007082X = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478576408741632933841 : Int) * 32 - (24 : Int) * 217999941800047045000) * (217999941800047045000 : Int) = (315076452391597650091 : Int) * 217999941800047045000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G007082X - pinnedEdge 4) = N3.frac (315076452391597650091) (217999941800047045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G007082P04U = N3.frac (315076452391597650091) (217999941800047045000) := rfl
  have hInt9 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (315076452391597650091 : Int) * 217999941800047045000 = (315076452391597650091 : Int) * 217999941800047045000 := rfl
  have hBridge12 : (q11EdgeS004G007082X - pinnedEdge 4) = q11EdgeS004G007082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G007082P04LogArgument_exact : q11EdgeS004G007082P04U ^ 2 + q11EdgeS004G007082Y ^ 2 = q11EdgeS004G007082P04LogArgument := by
  have hBridge1 : q11EdgeS004G007082P04U = N3.frac (315076452391597650091) (217999941800047045000) := rfl
  have hInt2 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315076452391597650091 : Int) * (315076452391597650091 : Int) * (47523974624823898854523964213232025000000 : Int) = (99273170851674700557768233820793272308281 : Int) * 217999941800047045000 * 217999941800047045000 := rfl
  have hBridge6 : (q11EdgeS004G007082P04U * q11EdgeS004G007082P04U) = N3.frac (99273170851674700557768233820793272308281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P04U ^ 2) = (q11EdgeS004G007082P04U * q11EdgeS004G007082P04U) := pow_two q11EdgeS004G007082P04U
  have hBridge8 : (q11EdgeS004G007082P04U ^ 2) = N3.frac (99273170851674700557768233820793272308281) (47523974624823898854523964213232025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((99273170851674700557768233820793272308281 : Int) * 1900958984992955954180958568529281 + (755147958349013669476000000000000 : Int) * 47523974624823898854523964213232025000000) * (47523974624823898854523964213232025000000 : Int) = (118151869810400042294668233820793272308281 : Int) * 47523974624823898854523964213232025000000 * 1900958984992955954180958568529281 := rfl
  have hBridge21 : ((q11EdgeS004G007082P04U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = N3.frac (118151869810400042294668233820793272308281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G007082P04LogArgument = N3.frac (118151869810400042294668233820793272308281) (47523974624823898854523964213232025000000) := rfl
  have hInt23 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118151869810400042294668233820793272308281 : Int) * 47523974624823898854523964213232025000000 = (118151869810400042294668233820793272308281 : Int) * 47523974624823898854523964213232025000000 := rfl
  have hBridge26 : ((q11EdgeS004G007082P04U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = q11EdgeS004G007082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G007082P04AtanArgument_exact : q11EdgeS004G007082P04U / q11EdgeS004G007082Y = q11EdgeS004G007082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G007082P04U = N3.frac (315076452391597650091) (217999941800047045000) := rfl
  have hBridge2 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27479955574000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (315076452391597650091 : Int) * 43599988360009409 * (137399777870000000000 : Int) = (315076452391597650091 : Int) * 217999941800047045000 * (27479955574000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G007082P04U / q11EdgeS004G007082Y) = N3.frac (315076452391597650091) (137399777870000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G007082P04AtanArgument = N3.frac (315076452391597650091) (137399777870000000000) := rfl
  have hInt10 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (315076452391597650091 : Int) * 137399777870000000000 = (315076452391597650091 : Int) * 137399777870000000000 := rfl
  have hBridge13 : (q11EdgeS004G007082P04U / q11EdgeS004G007082Y) = q11EdgeS004G007082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G007082P04LogK : Int := 1
def q11EdgeS004G007082P04LogDown : Rat := ((1366777039647 : Rat) / 1099511627776)
def q11EdgeS004G007082P04LogUp : Rat := ((42711782489 : Rat) / 34359738368)
def q11EdgeS004G007082P04LogY : Rat := ((267265411871 : Rat) / 2466288667423)
theorem q11EdgeS004G007082P04LogK_exact : logRed q11EdgeS004G007082P04LogArgument = q11EdgeS004G007082P04LogK := by
  have hBridge1 : q11EdgeS004G007082P04LogArgument = N3.frac (118151869810400042294668233820793272308281) (47523974624823898854523964213232025000000) := rfl
  have hInt2 : (47523974624823898854523964213232025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3067694824945516388369425625235693458121 : Int) * 118151869810400042294668233820793272308281 + (-7626758545268533108410011863768690199075 : Int) * 47523974624823898854523964213232025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G007082P04LogArgument.num = (118151869810400042294668233820793272308281 : Int) ∧ q11EdgeS004G007082P04LogArgument.den = (47523974624823898854523964213232025000000 : Nat) := N3.canonical hInt2 (3067694824945516388369425625235693458121) (-7626758545268533108410011863768690199075) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 118151869810400042294668233820793272308281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (118151869810400042294668233820793272308281 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 118151869810400042294668233820793272308281 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 47523974624823898854523964213232025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (47523974624823898854523964213232025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 47523974624823898854523964213232025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (95047949249647797709047928426464050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118151869810400042294668233820793272308281 : Int) * 1 * (95047949249647797709047928426464050000000 : Int) = (118151869810400042294668233820793272308281 : Int) * 47523974624823898854523964213232025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G007082P04LogArgument / pow2z (1 : Int)) = N3.frac (118151869810400042294668233820793272308281) (95047949249647797709047928426464050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (95047949249647797709047928426464050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95047949249647797709047928426464049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (118151869810400042294668233820793272308281 : Int) * 3 ≤ (4 : Int) * 95047949249647797709047928426464050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25736187567391063952187012243476383075157 rfl
  have hBridge42 : (q11EdgeS004G007082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (95047949249647797709047928426464050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95047949249647797709047928426464049999999 rfl
  have hInt45 : (2 : Int) * 95047949249647797709047928426464050000000 ≤ (118151869810400042294668233820793272308281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164359710931904531465908844609451716924843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G007082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G007082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G007082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 118151869810400042294668233820793272308281 : Int) - (Nat.log2 47523974624823898854523964213232025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G007082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G007082P04LogDown_exact : rdn (q11EdgeS004G007082P04LogArgument / pow2z q11EdgeS004G007082P04LogK) = q11EdgeS004G007082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G007082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G007082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P04LogArgument = N3.frac (118151869810400042294668233820793272308281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95047949249647797709047928426464050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118151869810400042294668233820793272308281 : Int) * 1 * (95047949249647797709047928426464050000000 : Int) = (118151869810400042294668233820793272308281 : Int) * 47523974624823898854523964213232025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P04LogArgument / pow2z q11EdgeS004G007082P04LogK) = N3.frac (118151869810400042294668233820793272308281) (95047949249647797709047928426464050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (95047949249647797709047928426464050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1366777039647 : Int) * 95047949249647797709047928426464050000000 ≤ (118151869810400042294668233820793272308281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59071086984279772618913520397476844413056 rfl
  have hInt18 : (118151869810400042294668233820793272308281 : Int) * 1099511627776 < ((1366777039647 : Int)+1) * 95047949249647797709047928426464050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35976862265368025090134408028987205586943 rfl
  have hBridge19 : (rdn (q11EdgeS004G007082P04LogArgument / pow2z q11EdgeS004G007082P04LogK)) = N3.frac (1366777039647) 1099511627776 := root129_rdn_cert (1366777039647 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082P04LogDown = N3.frac (1366777039647) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1366777039647 : Int) * 1099511627776 = (1366777039647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G007082P04LogArgument / pow2z q11EdgeS004G007082P04LogK)) = q11EdgeS004G007082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082P04LogUp_exact : rup (q11EdgeS004G007082P04LogArgument / pow2z q11EdgeS004G007082P04LogK) = q11EdgeS004G007082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G007082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G007082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P04LogArgument = N3.frac (118151869810400042294668233820793272308281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95047949249647797709047928426464050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118151869810400042294668233820793272308281 : Int) * 1 * (95047949249647797709047928426464050000000 : Int) = (118151869810400042294668233820793272308281 : Int) * 47523974624823898854523964213232025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P04LogArgument / pow2z q11EdgeS004G007082P04LogK) = N3.frac (118151869810400042294668233820793272308281) (95047949249647797709047928426464050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (95047949249647797709047928426464050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1366777039648 : Int)-1) * 95047949249647797709047928426464050000000 < (118151869810400042294668233820793272308281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59071086984279772618913520397476844413055 rfl
  have hInt18 : (118151869810400042294668233820793272308281 : Int) * 1099511627776 ≤ (1366777039648 : Int) * 95047949249647797709047928426464050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35976862265368025090134408028987205586944 rfl
  have hBridge19 : (rup (q11EdgeS004G007082P04LogArgument / pow2z q11EdgeS004G007082P04LogK)) = N3.frac (1366777039648) 1099511627776 := root129_rup_cert (1366777039648 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082P04LogUp = N3.frac (42711782489) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1366777039648 : Int) * 34359738368 = (42711782489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G007082P04LogArgument / pow2z q11EdgeS004G007082P04LogK)) = q11EdgeS004G007082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082P04LogY_exact : logCoordinate q11EdgeS004G007082P04LogDown = q11EdgeS004G007082P04LogY := by
  have hBridge1 : q11EdgeS004G007082P04LogDown = N3.frac (1366777039647) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1366777039647 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (267265411871 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G007082P04LogDown - (1 : Rat)) = N3.frac (267265411871) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1366777039647 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2466288667423 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G007082P04LogDown + (1 : Rat)) = N3.frac (2466288667423) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (267265411871 : Int) * 1099511627776 * (2466288667423 : Int) = (267265411871 : Int) * 1099511627776 * (2466288667423 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G007082P04LogDown - (1 : Rat)) / (q11EdgeS004G007082P04LogDown + (1 : Rat))) = N3.frac (267265411871) (2466288667423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G007082P04LogDown = ((q11EdgeS004G007082P04LogDown - (1 : Rat)) / (q11EdgeS004G007082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G007082P04LogDown = N3.frac (267265411871) (2466288667423) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G007082P04LogY = N3.frac (267265411871) (2466288667423) := rfl
  have hInt23 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (267265411871 : Int) * 2466288667423 = (267265411871 : Int) * 2466288667423 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G007082P04LogDown = q11EdgeS004G007082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G007082P04LogH0 : Rat := ((4137643154935882007647046039373551159510315069936422539152890377980710165754908486678786787192562694066976838349225310851440436 : Rat) / 4121395308875190799684756446273526148659837457461448378732904216838275619013470123297487058429656750968887390171946809160446255)
def q11EdgeS004G007082P04LogH1 : Rat := ((227462746793674251320540875615333674432340748537334744070330902001063796407757096905253773388386031941 : Rat) / 677573570828170104994659420178104926224630535005497245793139069851940714394781556382350697508966202095)
def q11EdgeS004G007082P04LogH2 : Rat := ((22467756798961721225895594167057035512147729374515106954927475273346342661536 : Rat) / 111395755436557775986304295549383293152152673459804209562150768887443565819055)
def q11EdgeS004G007082P04LogH3 : Rat := ((528079513711214831572558161360090331464766023142745 : Rat) / 3662779914545476492775797164011025157596905240761059)
def q11EdgeS004G007082P04LogH4 : Rat := ((67551254905093465525555988 : Rat) / 602175399314852593044631971)
def q11EdgeS004G007082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082P04LogP1 : Rat := ((71430800382575267720641 : Rat) / 6082579791059117101460929)
def q11EdgeS004G007082P04LogP2 : Rat := ((5102359243295315013362961757120135491617450881 : Rat) / 36997776914600772654300981454656819773706113543041)
def q11EdgeS004G007082P04LogP3 : Rat := ((364465604588015441167119417214519742960550920785068893472651647334721 : Rat) / 225041930174864193911725849594713723539702370625867090024547007853421345089)
def q11EdgeS004G007082P04LogP4 : Rat := ((26034069847641139625145563827712455055309911593206960189144242929604082444895880732447676161 : Rat) / 1368835496622565868676079636723444295403294010112115648066947615862506493726831427035051914159527681)
def q11EdgeS004G007082P04LogP5 : Rat := ((1859634446432875958155024182012865330421989987409268250909862768916449530276109092102193401909696457735935783339201 : Rat) / 8326051129040789494312639285401062926585530217093835108551321650178334583865596208681792037231629799937146242771609715475649)
def q11EdgeS004G007082P04LogP6 : Rat := ((132835176927707622198363445721397948030130415163803285262152951356983346462751088728259482032960909996101269305431211595931472983012147841 : Rat) / 50643870336828451402155555959765847970204115707233743090631190389739928254283801569595311998230274978688566547700805044032371212026189499518024417921)
theorem q11EdgeS004G007082P04LogH6_exact : hsum (q11EdgeS004G007082P04LogY ^ 2) 6 0 = q11EdgeS004G007082P04LogH6 := by
  have hBridge1 : q11EdgeS004G007082P04LogY = N3.frac (267265411871) (2466288667423) := rfl
  have hInt2 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267265411871 : Int) * (267265411871 : Int) * (6082579791059117101460929 : Int) = (71430800382575267720641 : Int) * 2466288667423 * 2466288667423 := rfl
  have hBridge6 : (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) = N3.frac (71430800382575267720641) (6082579791059117101460929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P04LogY ^ 2) = (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) := pow_two q11EdgeS004G007082P04LogY
  have hBridge8 : (q11EdgeS004G007082P04LogY ^ 2) = N3.frac (71430800382575267720641) (6082579791059117101460929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G007082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G007082P04LogH5_exact : hsum (q11EdgeS004G007082P04LogY ^ 2) 5 1 = q11EdgeS004G007082P04LogH5 := by
  have hBridge1 : q11EdgeS004G007082P04LogY = N3.frac (267265411871) (2466288667423) := rfl
  have hInt2 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267265411871 : Int) * (267265411871 : Int) * (6082579791059117101460929 : Int) = (71430800382575267720641 : Int) * 2466288667423 * 2466288667423 := rfl
  have hBridge6 : (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) = N3.frac (71430800382575267720641) (6082579791059117101460929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P04LogY ^ 2) = (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) := pow_two q11EdgeS004G007082P04LogY
  have hBridge8 : (q11EdgeS004G007082P04LogY ^ 2) = N3.frac (71430800382575267720641) (6082579791059117101460929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71430800382575267720641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6082579791059117101460929 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G007082P04LogY ^ 2) * q11EdgeS004G007082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082P04LogY ^ 2) * q11EdgeS004G007082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082P04LogY ^ 2) * q11EdgeS004G007082P04LogH6)) = q11EdgeS004G007082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P04LogY ^ 2) 5 0 q11EdgeS004G007082P04LogH6 q11EdgeS004G007082P04LogH5 q11EdgeS004G007082P04LogH6_exact hBridge32
theorem q11EdgeS004G007082P04LogH4_exact : hsum (q11EdgeS004G007082P04LogY ^ 2) 4 2 = q11EdgeS004G007082P04LogH4 := by
  have hBridge1 : q11EdgeS004G007082P04LogY = N3.frac (267265411871) (2466288667423) := rfl
  have hInt2 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267265411871 : Int) * (267265411871 : Int) * (6082579791059117101460929 : Int) = (71430800382575267720641 : Int) * 2466288667423 * 2466288667423 := rfl
  have hBridge6 : (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) = N3.frac (71430800382575267720641) (6082579791059117101460929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P04LogY ^ 2) = (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) := pow_two q11EdgeS004G007082P04LogY
  have hBridge8 : (q11EdgeS004G007082P04LogY ^ 2) = N3.frac (71430800382575267720641) (6082579791059117101460929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P04LogH4 = N3.frac (67551254905093465525555988) (602175399314852593044631971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66908377701650288116070219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71430800382575267720641 : Int) * (1 : Int) * (66908377701650288116070219 : Int) = (71430800382575267720641 : Int) * 6082579791059117101460929 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G007082P04LogY ^ 2) * q11EdgeS004G007082P04LogH5) = N3.frac (71430800382575267720641) (66908377701650288116070219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66908377701650288116070219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (602175399314852593044631971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66908377701650288116070219 + (71430800382575267720641 : Int) * 9) * (602175399314852593044631971 : Int) = (67551254905093465525555988 : Int) * 9 * 66908377701650288116070219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082P04LogY ^ 2) * q11EdgeS004G007082P04LogH5)) = N3.frac (67551254905093465525555988) (602175399314852593044631971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (602175399314852593044631971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (602175399314852593044631971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67551254905093465525555988 : Int) * 602175399314852593044631971 = (67551254905093465525555988 : Int) * 602175399314852593044631971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082P04LogY ^ 2) * q11EdgeS004G007082P04LogH5)) = q11EdgeS004G007082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P04LogY ^ 2) 4 1 q11EdgeS004G007082P04LogH5 q11EdgeS004G007082P04LogH4 q11EdgeS004G007082P04LogH5_exact hBridge32
theorem q11EdgeS004G007082P04LogH3_exact : hsum (q11EdgeS004G007082P04LogY ^ 2) 3 3 = q11EdgeS004G007082P04LogH3 := by
  have hBridge1 : q11EdgeS004G007082P04LogY = N3.frac (267265411871) (2466288667423) := rfl
  have hInt2 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267265411871 : Int) * (267265411871 : Int) * (6082579791059117101460929 : Int) = (71430800382575267720641 : Int) * 2466288667423 * 2466288667423 := rfl
  have hBridge6 : (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) = N3.frac (71430800382575267720641) (6082579791059117101460929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P04LogY ^ 2) = (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) := pow_two q11EdgeS004G007082P04LogY
  have hBridge8 : (q11EdgeS004G007082P04LogY ^ 2) = N3.frac (71430800382575267720641) (6082579791059117101460929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P04LogH3 = N3.frac (528079513711214831572558161360090331464766023142745) (3662779914545476492775797164011025157596905240761059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P04LogH4 = N3.frac (67551254905093465525555988) (602175399314852593044631971) := rfl
  have hInt19 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (602175399314852593044631971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3662779914545476492775797164011025157596905240761059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71430800382575267720641 : Int) * (67551254905093465525555988 : Int) * (3662779914545476492775797164011025157596905240761059 : Int) = (4825240204718189747444280787086737522350988748308 : Int) * 6082579791059117101460929 * 602175399314852593044631971 := rfl
  have hBridge23 : ((q11EdgeS004G007082P04LogY ^ 2) * q11EdgeS004G007082P04LogH4) = N3.frac (4825240204718189747444280787086737522350988748308) (3662779914545476492775797164011025157596905240761059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3662779914545476492775797164011025157596905240761059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3662779914545476492775797164011025157596905240761059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3662779914545476492775797164011025157596905240761059 + (4825240204718189747444280787086737522350988748308 : Int) * 7) * (3662779914545476492775797164011025157596905240761059 : Int) = (528079513711214831572558161360090331464766023142745 : Int) * 7 * 3662779914545476492775797164011025157596905240761059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082P04LogY ^ 2) * q11EdgeS004G007082P04LogH4)) = N3.frac (528079513711214831572558161360090331464766023142745) (3662779914545476492775797164011025157596905240761059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3662779914545476492775797164011025157596905240761059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3662779914545476492775797164011025157596905240761059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (528079513711214831572558161360090331464766023142745 : Int) * 3662779914545476492775797164011025157596905240761059 = (528079513711214831572558161360090331464766023142745 : Int) * 3662779914545476492775797164011025157596905240761059 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082P04LogY ^ 2) * q11EdgeS004G007082P04LogH4)) = q11EdgeS004G007082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P04LogY ^ 2) 3 2 q11EdgeS004G007082P04LogH4 q11EdgeS004G007082P04LogH3 q11EdgeS004G007082P04LogH4_exact hBridge32
theorem q11EdgeS004G007082P04LogH2_exact : hsum (q11EdgeS004G007082P04LogY ^ 2) 2 4 = q11EdgeS004G007082P04LogH2 := by
  have hBridge1 : q11EdgeS004G007082P04LogY = N3.frac (267265411871) (2466288667423) := rfl
  have hInt2 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267265411871 : Int) * (267265411871 : Int) * (6082579791059117101460929 : Int) = (71430800382575267720641 : Int) * 2466288667423 * 2466288667423 := rfl
  have hBridge6 : (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) = N3.frac (71430800382575267720641) (6082579791059117101460929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P04LogY ^ 2) = (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) := pow_two q11EdgeS004G007082P04LogY
  have hBridge8 : (q11EdgeS004G007082P04LogY ^ 2) = N3.frac (71430800382575267720641) (6082579791059117101460929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P04LogH2 = N3.frac (22467756798961721225895594167057035512147729374515106954927475273346342661536) (111395755436557775986304295549383293152152673459804209562150768887443565819055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P04LogH3 = N3.frac (528079513711214831572558161360090331464766023142745) (3662779914545476492775797164011025157596905240761059) := rfl
  have hInt19 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3662779914545476492775797164011025157596905240761059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22279151087311555197260859109876658630430534691960841912430153777488713163811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71430800382575267720641 : Int) * (528079513711214831572558161360090331464766023142745 : Int) * (22279151087311555197260859109876658630430534691960841912430153777488713163811 : Int) = (37721142330033205726947011436075376343438936510853008499464299171525899545 : Int) * 6082579791059117101460929 * 3662779914545476492775797164011025157596905240761059 := rfl
  have hBridge23 : ((q11EdgeS004G007082P04LogY ^ 2) * q11EdgeS004G007082P04LogH3) = N3.frac (37721142330033205726947011436075376343438936510853008499464299171525899545) (22279151087311555197260859109876658630430534691960841912430153777488713163811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22279151087311555197260859109876658630430534691960841912430153777488713163811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (111395755436557775986304295549383293152152673459804209562150768887443565819055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22279151087311555197260859109876658630430534691960841912430153777488713163811 + (37721142330033205726947011436075376343438936510853008499464299171525899545 : Int) * 5) * (111395755436557775986304295549383293152152673459804209562150768887443565819055 : Int) = (22467756798961721225895594167057035512147729374515106954927475273346342661536 : Int) * 5 * 22279151087311555197260859109876658630430534691960841912430153777488713163811 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082P04LogY ^ 2) * q11EdgeS004G007082P04LogH3)) = N3.frac (22467756798961721225895594167057035512147729374515106954927475273346342661536) (111395755436557775986304295549383293152152673459804209562150768887443565819055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111395755436557775986304295549383293152152673459804209562150768887443565819055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (111395755436557775986304295549383293152152673459804209562150768887443565819055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22467756798961721225895594167057035512147729374515106954927475273346342661536 : Int) * 111395755436557775986304295549383293152152673459804209562150768887443565819055 = (22467756798961721225895594167057035512147729374515106954927475273346342661536 : Int) * 111395755436557775986304295549383293152152673459804209562150768887443565819055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082P04LogY ^ 2) * q11EdgeS004G007082P04LogH3)) = q11EdgeS004G007082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P04LogY ^ 2) 2 3 q11EdgeS004G007082P04LogH3 q11EdgeS004G007082P04LogH2 q11EdgeS004G007082P04LogH3_exact hBridge32
theorem q11EdgeS004G007082P04LogH1_exact : hsum (q11EdgeS004G007082P04LogY ^ 2) 1 5 = q11EdgeS004G007082P04LogH1 := by
  have hBridge1 : q11EdgeS004G007082P04LogY = N3.frac (267265411871) (2466288667423) := rfl
  have hInt2 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267265411871 : Int) * (267265411871 : Int) * (6082579791059117101460929 : Int) = (71430800382575267720641 : Int) * 2466288667423 * 2466288667423 := rfl
  have hBridge6 : (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) = N3.frac (71430800382575267720641) (6082579791059117101460929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P04LogY ^ 2) = (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) := pow_two q11EdgeS004G007082P04LogY
  have hBridge8 : (q11EdgeS004G007082P04LogY ^ 2) = N3.frac (71430800382575267720641) (6082579791059117101460929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P04LogH1 = N3.frac (227462746793674251320540875615333674432340748537334744070330902001063796407757096905253773388386031941) (677573570828170104994659420178104926224630535005497245793139069851940714394781556382350697508966202095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P04LogH2 = N3.frac (22467756798961721225895594167057035512147729374515106954927475273346342661536) (111395755436557775986304295549383293152152673459804209562150768887443565819055) := rfl
  have hInt19 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111395755436557775986304295549383293152152673459804209562150768887443565819055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (677573570828170104994659420178104926224630535005497245793139069851940714394781556382350697508966202095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71430800382575267720641 : Int) * (22467756798961721225895594167057035512147729374515106954927475273346342661536 : Int) * (677573570828170104994659420178104926224630535005497245793139069851940714394781556382350697508966202095 : Int) = (1604889850950882988987735555965365690797236868835662139284545383750224942829911444470207552063964576 : Int) * 6082579791059117101460929 * 111395755436557775986304295549383293152152673459804209562150768887443565819055 := rfl
  have hBridge23 : ((q11EdgeS004G007082P04LogY ^ 2) * q11EdgeS004G007082P04LogH2) = N3.frac (1604889850950882988987735555965365690797236868835662139284545383750224942829911444470207552063964576) (677573570828170104994659420178104926224630535005497245793139069851940714394781556382350697508966202095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (677573570828170104994659420178104926224630535005497245793139069851940714394781556382350697508966202095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (677573570828170104994659420178104926224630535005497245793139069851940714394781556382350697508966202095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 677573570828170104994659420178104926224630535005497245793139069851940714394781556382350697508966202095 + (1604889850950882988987735555965365690797236868835662139284545383750224942829911444470207552063964576 : Int) * 3) * (677573570828170104994659420178104926224630535005497245793139069851940714394781556382350697508966202095 : Int) = (227462746793674251320540875615333674432340748537334744070330902001063796407757096905253773388386031941 : Int) * 3 * 677573570828170104994659420178104926224630535005497245793139069851940714394781556382350697508966202095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082P04LogY ^ 2) * q11EdgeS004G007082P04LogH2)) = N3.frac (227462746793674251320540875615333674432340748537334744070330902001063796407757096905253773388386031941) (677573570828170104994659420178104926224630535005497245793139069851940714394781556382350697508966202095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (677573570828170104994659420178104926224630535005497245793139069851940714394781556382350697508966202095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (677573570828170104994659420178104926224630535005497245793139069851940714394781556382350697508966202095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227462746793674251320540875615333674432340748537334744070330902001063796407757096905253773388386031941 : Int) * 677573570828170104994659420178104926224630535005497245793139069851940714394781556382350697508966202095 = (227462746793674251320540875615333674432340748537334744070330902001063796407757096905253773388386031941 : Int) * 677573570828170104994659420178104926224630535005497245793139069851940714394781556382350697508966202095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082P04LogY ^ 2) * q11EdgeS004G007082P04LogH2)) = q11EdgeS004G007082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P04LogY ^ 2) 1 4 q11EdgeS004G007082P04LogH2 q11EdgeS004G007082P04LogH1 q11EdgeS004G007082P04LogH2_exact hBridge32
theorem q11EdgeS004G007082P04LogH0_exact : hsum (q11EdgeS004G007082P04LogY ^ 2) 0 6 = q11EdgeS004G007082P04LogH0 := by
  have hBridge1 : q11EdgeS004G007082P04LogY = N3.frac (267265411871) (2466288667423) := rfl
  have hInt2 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267265411871 : Int) * (267265411871 : Int) * (6082579791059117101460929 : Int) = (71430800382575267720641 : Int) * 2466288667423 * 2466288667423 := rfl
  have hBridge6 : (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) = N3.frac (71430800382575267720641) (6082579791059117101460929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P04LogY ^ 2) = (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) := pow_two q11EdgeS004G007082P04LogY
  have hBridge8 : (q11EdgeS004G007082P04LogY ^ 2) = N3.frac (71430800382575267720641) (6082579791059117101460929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P04LogH0 = N3.frac (4137643154935882007647046039373551159510315069936422539152890377980710165754908486678786787192562694066976838349225310851440436) (4121395308875190799684756446273526148659837457461448378732904216838275619013470123297487058429656750968887390171946809160446255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P04LogH1 = N3.frac (227462746793674251320540875615333674432340748537334744070330902001063796407757096905253773388386031941) (677573570828170104994659420178104926224630535005497245793139069851940714394781556382350697508966202095) := rfl
  have hInt19 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (677573570828170104994659420178104926224630535005497245793139069851940714394781556382350697508966202095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4121395308875190799684756446273526148659837457461448378732904216838275619013470123297487058429656750968887390171946809160446255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (71430800382575267720641 : Int) * (227462746793674251320540875615333674432340748537334744070330902001063796407757096905253773388386031941 : Int) * (4121395308875190799684756446273526148659837457461448378732904216838275619013470123297487058429656750968887390171946809160446255 : Int) = (16247846060691207962289593100025010850477612474974160419986161142434546741438363381299728762905943098089448177278501690994181 : Int) * 6082579791059117101460929 * 677573570828170104994659420178104926224630535005497245793139069851940714394781556382350697508966202095 := rfl
  have hBridge23 : ((q11EdgeS004G007082P04LogY ^ 2) * q11EdgeS004G007082P04LogH1) = N3.frac (16247846060691207962289593100025010850477612474974160419986161142434546741438363381299728762905943098089448177278501690994181) (4121395308875190799684756446273526148659837457461448378732904216838275619013470123297487058429656750968887390171946809160446255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4121395308875190799684756446273526148659837457461448378732904216838275619013470123297487058429656750968887390171946809160446255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4121395308875190799684756446273526148659837457461448378732904216838275619013470123297487058429656750968887390171946809160446255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4121395308875190799684756446273526148659837457461448378732904216838275619013470123297487058429656750968887390171946809160446255 + (16247846060691207962289593100025010850477612474974160419986161142434546741438363381299728762905943098089448177278501690994181 : Int) * 1) * (4121395308875190799684756446273526148659837457461448378732904216838275619013470123297487058429656750968887390171946809160446255 : Int) = (4137643154935882007647046039373551159510315069936422539152890377980710165754908486678786787192562694066976838349225310851440436 : Int) * 1 * 4121395308875190799684756446273526148659837457461448378732904216838275619013470123297487058429656750968887390171946809160446255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082P04LogY ^ 2) * q11EdgeS004G007082P04LogH1)) = N3.frac (4137643154935882007647046039373551159510315069936422539152890377980710165754908486678786787192562694066976838349225310851440436) (4121395308875190799684756446273526148659837457461448378732904216838275619013470123297487058429656750968887390171946809160446255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4121395308875190799684756446273526148659837457461448378732904216838275619013470123297487058429656750968887390171946809160446255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4121395308875190799684756446273526148659837457461448378732904216838275619013470123297487058429656750968887390171946809160446255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4137643154935882007647046039373551159510315069936422539152890377980710165754908486678786787192562694066976838349225310851440436 : Int) * 4121395308875190799684756446273526148659837457461448378732904216838275619013470123297487058429656750968887390171946809160446255 = (4137643154935882007647046039373551159510315069936422539152890377980710165754908486678786787192562694066976838349225310851440436 : Int) * 4121395308875190799684756446273526148659837457461448378732904216838275619013470123297487058429656750968887390171946809160446255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082P04LogY ^ 2) * q11EdgeS004G007082P04LogH1)) = q11EdgeS004G007082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P04LogY ^ 2) 0 5 q11EdgeS004G007082P04LogH1 q11EdgeS004G007082P04LogH0 q11EdgeS004G007082P04LogH1_exact hBridge32
theorem q11EdgeS004G007082P04LogP0_exact : (q11EdgeS004G007082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G007082P04LogP0 := by
  have hBridge1 : q11EdgeS004G007082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G007082P04LogP1_exact : (q11EdgeS004G007082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G007082P04LogP1 := by
  have hBridge1 : q11EdgeS004G007082P04LogP1 = N3.frac (71430800382575267720641) (6082579791059117101460929) := rfl
  have hBridge2 : q11EdgeS004G007082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082P04LogY = N3.frac (267265411871) (2466288667423) := rfl
  have hInt4 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (267265411871 : Int) * (267265411871 : Int) * (6082579791059117101460929 : Int) = (71430800382575267720641 : Int) * 2466288667423 * 2466288667423 := rfl
  have hBridge8 : (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) = N3.frac (71430800382575267720641) (6082579791059117101460929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P04LogY ^ 2) = (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) := pow_two q11EdgeS004G007082P04LogY
  have hBridge10 : (q11EdgeS004G007082P04LogY ^ 2) = N3.frac (71430800382575267720641) (6082579791059117101460929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (71430800382575267720641 : Int) * (6082579791059117101460929 : Int) = (71430800382575267720641 : Int) * 1 * 6082579791059117101460929 := rfl
  have hBridge15 : (q11EdgeS004G007082P04LogP0 * (q11EdgeS004G007082P04LogY ^ 2)) = N3.frac (71430800382575267720641) (6082579791059117101460929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71430800382575267720641 : Int) * 6082579791059117101460929 = (71430800382575267720641 : Int) * 6082579791059117101460929 := rfl
  have hBridge19 : (q11EdgeS004G007082P04LogP0 * (q11EdgeS004G007082P04LogY ^ 2)) = q11EdgeS004G007082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P04LogY ^ 2) 0 q11EdgeS004G007082P04LogP0 q11EdgeS004G007082P04LogP1 q11EdgeS004G007082P04LogP0_exact hBridge19
theorem q11EdgeS004G007082P04LogP2_exact : (q11EdgeS004G007082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G007082P04LogP2 := by
  have hBridge1 : q11EdgeS004G007082P04LogP2 = N3.frac (5102359243295315013362961757120135491617450881) (36997776914600772654300981454656819773706113543041) := rfl
  have hBridge2 : q11EdgeS004G007082P04LogP1 = N3.frac (71430800382575267720641) (6082579791059117101460929) := rfl
  have hBridge3 : q11EdgeS004G007082P04LogY = N3.frac (267265411871) (2466288667423) := rfl
  have hInt4 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (267265411871 : Int) * (267265411871 : Int) * (6082579791059117101460929 : Int) = (71430800382575267720641 : Int) * 2466288667423 * 2466288667423 := rfl
  have hBridge8 : (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) = N3.frac (71430800382575267720641) (6082579791059117101460929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P04LogY ^ 2) = (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) := pow_two q11EdgeS004G007082P04LogY
  have hBridge10 : (q11EdgeS004G007082P04LogY ^ 2) = N3.frac (71430800382575267720641) (6082579791059117101460929) := hBridge9.trans hBridge8
  have hInt11 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36997776914600772654300981454656819773706113543041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71430800382575267720641 : Int) * (71430800382575267720641 : Int) * (36997776914600772654300981454656819773706113543041 : Int) = (5102359243295315013362961757120135491617450881 : Int) * 6082579791059117101460929 * 6082579791059117101460929 := rfl
  have hBridge15 : (q11EdgeS004G007082P04LogP1 * (q11EdgeS004G007082P04LogY ^ 2)) = N3.frac (5102359243295315013362961757120135491617450881) (36997776914600772654300981454656819773706113543041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36997776914600772654300981454656819773706113543041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36997776914600772654300981454656819773706113543041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5102359243295315013362961757120135491617450881 : Int) * 36997776914600772654300981454656819773706113543041 = (5102359243295315013362961757120135491617450881 : Int) * 36997776914600772654300981454656819773706113543041 := rfl
  have hBridge19 : (q11EdgeS004G007082P04LogP1 * (q11EdgeS004G007082P04LogY ^ 2)) = q11EdgeS004G007082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P04LogY ^ 2) 1 q11EdgeS004G007082P04LogP1 q11EdgeS004G007082P04LogP2 q11EdgeS004G007082P04LogP1_exact hBridge19
theorem q11EdgeS004G007082P04LogP3_exact : (q11EdgeS004G007082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G007082P04LogP3 := by
  have hBridge1 : q11EdgeS004G007082P04LogP3 = N3.frac (364465604588015441167119417214519742960550920785068893472651647334721) (225041930174864193911725849594713723539702370625867090024547007853421345089) := rfl
  have hBridge2 : q11EdgeS004G007082P04LogP2 = N3.frac (5102359243295315013362961757120135491617450881) (36997776914600772654300981454656819773706113543041) := rfl
  have hBridge3 : q11EdgeS004G007082P04LogY = N3.frac (267265411871) (2466288667423) := rfl
  have hInt4 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (267265411871 : Int) * (267265411871 : Int) * (6082579791059117101460929 : Int) = (71430800382575267720641 : Int) * 2466288667423 * 2466288667423 := rfl
  have hBridge8 : (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) = N3.frac (71430800382575267720641) (6082579791059117101460929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P04LogY ^ 2) = (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) := pow_two q11EdgeS004G007082P04LogY
  have hBridge10 : (q11EdgeS004G007082P04LogY ^ 2) = N3.frac (71430800382575267720641) (6082579791059117101460929) := hBridge9.trans hBridge8
  have hInt11 : (36997776914600772654300981454656819773706113543041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (225041930174864193911725849594713723539702370625867090024547007853421345089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5102359243295315013362961757120135491617450881 : Int) * (71430800382575267720641 : Int) * (225041930174864193911725849594713723539702370625867090024547007853421345089 : Int) = (364465604588015441167119417214519742960550920785068893472651647334721 : Int) * 36997776914600772654300981454656819773706113543041 * 6082579791059117101460929 := rfl
  have hBridge15 : (q11EdgeS004G007082P04LogP2 * (q11EdgeS004G007082P04LogY ^ 2)) = N3.frac (364465604588015441167119417214519742960550920785068893472651647334721) (225041930174864193911725849594713723539702370625867090024547007853421345089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (225041930174864193911725849594713723539702370625867090024547007853421345089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (225041930174864193911725849594713723539702370625867090024547007853421345089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (364465604588015441167119417214519742960550920785068893472651647334721 : Int) * 225041930174864193911725849594713723539702370625867090024547007853421345089 = (364465604588015441167119417214519742960550920785068893472651647334721 : Int) * 225041930174864193911725849594713723539702370625867090024547007853421345089 := rfl
  have hBridge19 : (q11EdgeS004G007082P04LogP2 * (q11EdgeS004G007082P04LogY ^ 2)) = q11EdgeS004G007082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P04LogY ^ 2) 2 q11EdgeS004G007082P04LogP2 q11EdgeS004G007082P04LogP3 q11EdgeS004G007082P04LogP2_exact hBridge19
theorem q11EdgeS004G007082P04LogP4_exact : (q11EdgeS004G007082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G007082P04LogP4 := by
  have hBridge1 : q11EdgeS004G007082P04LogP4 = N3.frac (26034069847641139625145563827712455055309911593206960189144242929604082444895880732447676161) (1368835496622565868676079636723444295403294010112115648066947615862506493726831427035051914159527681) := rfl
  have hBridge2 : q11EdgeS004G007082P04LogP3 = N3.frac (364465604588015441167119417214519742960550920785068893472651647334721) (225041930174864193911725849594713723539702370625867090024547007853421345089) := rfl
  have hBridge3 : q11EdgeS004G007082P04LogY = N3.frac (267265411871) (2466288667423) := rfl
  have hInt4 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (267265411871 : Int) * (267265411871 : Int) * (6082579791059117101460929 : Int) = (71430800382575267720641 : Int) * 2466288667423 * 2466288667423 := rfl
  have hBridge8 : (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) = N3.frac (71430800382575267720641) (6082579791059117101460929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P04LogY ^ 2) = (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) := pow_two q11EdgeS004G007082P04LogY
  have hBridge10 : (q11EdgeS004G007082P04LogY ^ 2) = N3.frac (71430800382575267720641) (6082579791059117101460929) := hBridge9.trans hBridge8
  have hInt11 : (225041930174864193911725849594713723539702370625867090024547007853421345089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1368835496622565868676079636723444295403294010112115648066947615862506493726831427035051914159527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (364465604588015441167119417214519742960550920785068893472651647334721 : Int) * (71430800382575267720641 : Int) * (1368835496622565868676079636723444295403294010112115648066947615862506493726831427035051914159527681 : Int) = (26034069847641139625145563827712455055309911593206960189144242929604082444895880732447676161 : Int) * 225041930174864193911725849594713723539702370625867090024547007853421345089 * 6082579791059117101460929 := rfl
  have hBridge15 : (q11EdgeS004G007082P04LogP3 * (q11EdgeS004G007082P04LogY ^ 2)) = N3.frac (26034069847641139625145563827712455055309911593206960189144242929604082444895880732447676161) (1368835496622565868676079636723444295403294010112115648066947615862506493726831427035051914159527681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1368835496622565868676079636723444295403294010112115648066947615862506493726831427035051914159527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1368835496622565868676079636723444295403294010112115648066947615862506493726831427035051914159527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26034069847641139625145563827712455055309911593206960189144242929604082444895880732447676161 : Int) * 1368835496622565868676079636723444295403294010112115648066947615862506493726831427035051914159527681 = (26034069847641139625145563827712455055309911593206960189144242929604082444895880732447676161 : Int) * 1368835496622565868676079636723444295403294010112115648066947615862506493726831427035051914159527681 := rfl
  have hBridge19 : (q11EdgeS004G007082P04LogP3 * (q11EdgeS004G007082P04LogY ^ 2)) = q11EdgeS004G007082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P04LogY ^ 2) 3 q11EdgeS004G007082P04LogP3 q11EdgeS004G007082P04LogP4 q11EdgeS004G007082P04LogP3_exact hBridge19
theorem q11EdgeS004G007082P04LogP5_exact : (q11EdgeS004G007082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G007082P04LogP5 := by
  have hBridge1 : q11EdgeS004G007082P04LogP5 = N3.frac (1859634446432875958155024182012865330421989987409268250909862768916449530276109092102193401909696457735935783339201) (8326051129040789494312639285401062926585530217093835108551321650178334583865596208681792037231629799937146242771609715475649) := rfl
  have hBridge2 : q11EdgeS004G007082P04LogP4 = N3.frac (26034069847641139625145563827712455055309911593206960189144242929604082444895880732447676161) (1368835496622565868676079636723444295403294010112115648066947615862506493726831427035051914159527681) := rfl
  have hBridge3 : q11EdgeS004G007082P04LogY = N3.frac (267265411871) (2466288667423) := rfl
  have hInt4 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (267265411871 : Int) * (267265411871 : Int) * (6082579791059117101460929 : Int) = (71430800382575267720641 : Int) * 2466288667423 * 2466288667423 := rfl
  have hBridge8 : (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) = N3.frac (71430800382575267720641) (6082579791059117101460929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P04LogY ^ 2) = (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) := pow_two q11EdgeS004G007082P04LogY
  have hBridge10 : (q11EdgeS004G007082P04LogY ^ 2) = N3.frac (71430800382575267720641) (6082579791059117101460929) := hBridge9.trans hBridge8
  have hInt11 : (1368835496622565868676079636723444295403294010112115648066947615862506493726831427035051914159527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8326051129040789494312639285401062926585530217093835108551321650178334583865596208681792037231629799937146242771609715475649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26034069847641139625145563827712455055309911593206960189144242929604082444895880732447676161 : Int) * (71430800382575267720641 : Int) * (8326051129040789494312639285401062926585530217093835108551321650178334583865596208681792037231629799937146242771609715475649 : Int) = (1859634446432875958155024182012865330421989987409268250909862768916449530276109092102193401909696457735935783339201 : Int) * 1368835496622565868676079636723444295403294010112115648066947615862506493726831427035051914159527681 * 6082579791059117101460929 := rfl
  have hBridge15 : (q11EdgeS004G007082P04LogP4 * (q11EdgeS004G007082P04LogY ^ 2)) = N3.frac (1859634446432875958155024182012865330421989987409268250909862768916449530276109092102193401909696457735935783339201) (8326051129040789494312639285401062926585530217093835108551321650178334583865596208681792037231629799937146242771609715475649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8326051129040789494312639285401062926585530217093835108551321650178334583865596208681792037231629799937146242771609715475649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8326051129040789494312639285401062926585530217093835108551321650178334583865596208681792037231629799937146242771609715475649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1859634446432875958155024182012865330421989987409268250909862768916449530276109092102193401909696457735935783339201 : Int) * 8326051129040789494312639285401062926585530217093835108551321650178334583865596208681792037231629799937146242771609715475649 = (1859634446432875958155024182012865330421989987409268250909862768916449530276109092102193401909696457735935783339201 : Int) * 8326051129040789494312639285401062926585530217093835108551321650178334583865596208681792037231629799937146242771609715475649 := rfl
  have hBridge19 : (q11EdgeS004G007082P04LogP4 * (q11EdgeS004G007082P04LogY ^ 2)) = q11EdgeS004G007082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P04LogY ^ 2) 4 q11EdgeS004G007082P04LogP4 q11EdgeS004G007082P04LogP5 q11EdgeS004G007082P04LogP4_exact hBridge19
theorem q11EdgeS004G007082P04LogP6_exact : (q11EdgeS004G007082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G007082P04LogP6 := by
  have hBridge1 : q11EdgeS004G007082P04LogP6 = N3.frac (132835176927707622198363445721397948030130415163803285262152951356983346462751088728259482032960909996101269305431211595931472983012147841) (50643870336828451402155555959765847970204115707233743090631190389739928254283801569595311998230274978688566547700805044032371212026189499518024417921) := rfl
  have hBridge2 : q11EdgeS004G007082P04LogP5 = N3.frac (1859634446432875958155024182012865330421989987409268250909862768916449530276109092102193401909696457735935783339201) (8326051129040789494312639285401062926585530217093835108551321650178334583865596208681792037231629799937146242771609715475649) := rfl
  have hBridge3 : q11EdgeS004G007082P04LogY = N3.frac (267265411871) (2466288667423) := rfl
  have hInt4 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (267265411871 : Int) * (267265411871 : Int) * (6082579791059117101460929 : Int) = (71430800382575267720641 : Int) * 2466288667423 * 2466288667423 := rfl
  have hBridge8 : (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) = N3.frac (71430800382575267720641) (6082579791059117101460929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P04LogY ^ 2) = (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) := pow_two q11EdgeS004G007082P04LogY
  have hBridge10 : (q11EdgeS004G007082P04LogY ^ 2) = N3.frac (71430800382575267720641) (6082579791059117101460929) := hBridge9.trans hBridge8
  have hInt11 : (8326051129040789494312639285401062926585530217093835108551321650178334583865596208681792037231629799937146242771609715475649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50643870336828451402155555959765847970204115707233743090631190389739928254283801569595311998230274978688566547700805044032371212026189499518024417921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1859634446432875958155024182012865330421989987409268250909862768916449530276109092102193401909696457735935783339201 : Int) * (71430800382575267720641 : Int) * (50643870336828451402155555959765847970204115707233743090631190389739928254283801569595311998230274978688566547700805044032371212026189499518024417921 : Int) = (132835176927707622198363445721397948030130415163803285262152951356983346462751088728259482032960909996101269305431211595931472983012147841 : Int) * 8326051129040789494312639285401062926585530217093835108551321650178334583865596208681792037231629799937146242771609715475649 * 6082579791059117101460929 := rfl
  have hBridge15 : (q11EdgeS004G007082P04LogP5 * (q11EdgeS004G007082P04LogY ^ 2)) = N3.frac (132835176927707622198363445721397948030130415163803285262152951356983346462751088728259482032960909996101269305431211595931472983012147841) (50643870336828451402155555959765847970204115707233743090631190389739928254283801569595311998230274978688566547700805044032371212026189499518024417921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50643870336828451402155555959765847970204115707233743090631190389739928254283801569595311998230274978688566547700805044032371212026189499518024417921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50643870336828451402155555959765847970204115707233743090631190389739928254283801569595311998230274978688566547700805044032371212026189499518024417921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132835176927707622198363445721397948030130415163803285262152951356983346462751088728259482032960909996101269305431211595931472983012147841 : Int) * 50643870336828451402155555959765847970204115707233743090631190389739928254283801569595311998230274978688566547700805044032371212026189499518024417921 = (132835176927707622198363445721397948030130415163803285262152951356983346462751088728259482032960909996101269305431211595931472983012147841 : Int) * 50643870336828451402155555959765847970204115707233743090631190389739928254283801569595311998230274978688566547700805044032371212026189499518024417921 := rfl
  have hBridge19 : (q11EdgeS004G007082P04LogP5 * (q11EdgeS004G007082P04LogY ^ 2)) = q11EdgeS004G007082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P04LogY ^ 2) 5 q11EdgeS004G007082P04LogP5 q11EdgeS004G007082P04LogP6 q11EdgeS004G007082P04LogP5_exact hBridge19
def q11EdgeS004G007082P04LogPositive : QI := ⟨((1001365389829 : Rat) / 1099511627776), ((125170673729 : Rat) / 137438953472)⟩
theorem q11EdgeS004G007082P04LogPositive_exact : logPos q11EdgeS004G007082P04LogArgument q11EdgeS004G007082P04LogK = q11EdgeS004G007082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G007082P04LogArgument q11EdgeS004G007082P04LogK q11EdgeS004G007082P04LogDown q11EdgeS004G007082P04LogUp q11EdgeS004G007082P04LogY q11EdgeS004G007082P04LogH0 q11EdgeS004G007082P04LogP6 q11EdgeS004G007082P04LogPositive
    q11EdgeS004G007082P04LogDown_exact q11EdgeS004G007082P04LogUp_exact q11EdgeS004G007082P04LogY_exact q11EdgeS004G007082P04LogH0_exact q11EdgeS004G007082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P04LogDown = N3.frac (1366777039647) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G007082P04LogUp = N3.frac (42711782489) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G007082P04LogY = N3.frac (267265411871) (2466288667423) := rfl
  have hBridge7 : q11EdgeS004G007082P04LogH0 = N3.frac (4137643154935882007647046039373551159510315069936422539152890377980710165754908486678786787192562694066976838349225310851440436) (4121395308875190799684756446273526148659837457461448378732904216838275619013470123297487058429656750968887390171946809160446255) := rfl
  have hBridge8 : q11EdgeS004G007082P04LogP6 = N3.frac (132835176927707622198363445721397948030130415163803285262152951356983346462751088728259482032960909996101269305431211595931472983012147841) (50643870336828451402155555959765847970204115707233743090631190389739928254283801569595311998230274978688566547700805044032371212026189499518024417921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1366777039647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1366777039646 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G007082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2466288667423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2466288667422 rfl
  have hInt15 : (0 : Int) * 2466288667423 ≤ (267265411871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267265411871 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G007082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4121395308875190799684756446273526148659837457461448378732904216838275619013470123297487058429656750968887390171946809160446255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10164550544249197802379387704366243899341615920282375970380678154188768214717921672274382863939066287330353045640118962801953883643960850865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (267265411871 : Int) * (4137643154935882007647046039373551159510315069936422539152890377980710165754908486678786787192562694066976838349225310851440436 : Int) * (10164550544249197802379387704366243899341615920282375970380678154188768214717921672274382863939066287330353045640118962801953883643960850865 : Int) = (1105848901979162371370446131309671433470413975839536139710984870311127371743562296332119267557613096217799932761223090438488233821163815756 : Int) * 2466288667423 * 4121395308875190799684756446273526148659837457461448378732904216838275619013470123297487058429656750968887390171946809160446255 := rfl
  have hBridge21 : (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogH0) = N3.frac (1105848901979162371370446131309671433470413975839536139710984870311127371743562296332119267557613096217799932761223090438488233821163815756) (10164550544249197802379387704366243899341615920282375970380678154188768214717921672274382863939066287330353045640118962801953883643960850865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (10164550544249197802379387704366243899341615920282375970380678154188768214717921672274382863939066287330353045640118962801953883643960850865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10164550544249197802379387704366243899341615920282375970380678154188768214717921672274382863939066287330353045640118962801953883643960850865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1105848901979162371370446131309671433470413975839536139710984870311127371743562296332119267557613096217799932761223090438488233821163815756 : Int) * (10164550544249197802379387704366243899341615920282375970380678154188768214717921672274382863939066287330353045640118962801953883643960850865 : Int) = (2211697803958324742740892262619342866940827951679072279421969740622254743487124592664238535115226192435599865522446180876976467642327631512 : Int) * 1 * 10164550544249197802379387704366243899341615920282375970380678154188768214717921672274382863939066287330353045640118962801953883643960850865 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogH0)) = N3.frac (2211697803958324742740892262619342866940827951679072279421969740622254743487124592664238535115226192435599865522446180876976467642327631512) (10164550544249197802379387704366243899341615920282375970380678154188768214717921672274382863939066287330353045640118962801953883643960850865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (50643870336828451402155555959765847970204115707233743090631190389739928254283801569595311998230274978688566547700805044032371212026189499518024417921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (124902403486159839568774941977766618993540317936903611448573132062271891665793223664331777821503268211484684515055074036550913634982938292542783742443958330087583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (267265411871 : Int) * (132835176927707622198363445721397948030130415163803285262152951356983346462751088728259482032960909996101269305431211595931472983012147841 : Int) * (124902403486159839568774941977766618993540317936903611448573132062271891665793223664331777821503268211484684515055074036550913634982938292542783742443958330087583 : Int) = (35502248272540934038711668782880175298167058526598108966412212752622382444455060688711936062500422007750966745141962864445176354696450678921208420511 : Int) * 2466288667423 * 50643870336828451402155555959765847970204115707233743090631190389739928254283801569595311998230274978688566547700805044032371212026189499518024417921 := rfl
  have hBridge31 : (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogP6) = N3.frac (35502248272540934038711668782880175298167058526598108966412212752622382444455060688711936062500422007750966745141962864445176354696450678921208420511) (124902403486159839568774941977766618993540317936903611448573132062271891665793223664331777821503268211484684515055074036550913634982938292542783742443958330087583) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2466288667423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (267265411871 : Int) * (267265411871 : Int) * (6082579791059117101460929 : Int) = (71430800382575267720641 : Int) * 2466288667423 * 2466288667423 := rfl
  have hBridge36 : (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) = N3.frac (71430800382575267720641) (6082579791059117101460929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G007082P04LogY ^ 2) = (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogY) := pow_two q11EdgeS004G007082P04LogY
  have hBridge38 : (q11EdgeS004G007082P04LogY ^ 2) = N3.frac (71430800382575267720641) (6082579791059117101460929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6082579791059117101460929 - (71430800382575267720641 : Int) * 1) * (6082579791059117101460929 : Int) = (6011148990676541833740288 : Int) * 1 * 6082579791059117101460929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G007082P04LogY ^ 2)) = N3.frac (6011148990676541833740288) (6082579791059117101460929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (124902403486159839568774941977766618993540317936903611448573132062271891665793223664331777821503268211484684515055074036550913634982938292542783742443958330087583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6082579791059117101460929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (123435611605543958267546001372165734277330200242522923476363050676883587013787546142619722637754874333872091625377232800962674332476561356431054962402964092747776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6011148990676541833740288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (35502248272540934038711668782880175298167058526598108966412212752622382444455060688711936062500422007750966745141962864445176354696450678921208420511 : Int) * 6082579791059117101460929 * (123435611605543958267546001372165734277330200242522923476363050676883587013787546142619722637754874333872091625377232800962674332476561356431054962402964092747776 : Int) = (35502248272540934038711668782880175298167058526598108966412212752622382444455060688711936062500422007750966745141962864445176354696450678921208420511 : Int) * 124902403486159839568774941977766618993540317936903611448573132062271891665793223664331777821503268211484684515055074036550913634982938292542783742443958330087583 * (6011148990676541833740288 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogP6) / ((1 : Rat) - (q11EdgeS004G007082P04LogY ^ 2))) = N3.frac (35502248272540934038711668782880175298167058526598108966412212752622382444455060688711936062500422007750966745141962864445176354696450678921208420511) (123435611605543958267546001372165734277330200242522923476363050676883587013787546142619722637754874333872091625377232800962674332476561356431054962402964092747776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (123435611605543958267546001372165734277330200242522923476363050676883587013787546142619722637754874333872091625377232800962674332476561356431054962402964092747776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (61717805802771979133773000686082867138665100121261461738181525338441793506893773071309861318877437166936045812688616400481337166238280678215527481201482046373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (35502248272540934038711668782880175298167058526598108966412212752622382444455060688711936062500422007750966745141962864445176354696450678921208420511 : Int) * (61717805802771979133773000686082867138665100121261461738181525338441793506893773071309861318877437166936045812688616400481337166238280678215527481201482046373888 : Int) = (35502248272540934038711668782880175298167058526598108966412212752622382444455060688711936062500422007750966745141962864445176354696450678921208420511 : Int) * 1 * 123435611605543958267546001372165734277330200242522923476363050676883587013787546142619722637754874333872091625377232800962674332476561356431054962402964092747776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogP6) / ((1 : Rat) - (q11EdgeS004G007082P04LogY ^ 2)))) = N3.frac (35502248272540934038711668782880175298167058526598108966412212752622382444455060688711936062500422007750966745141962864445176354696450678921208420511) (61717805802771979133773000686082867138665100121261461738181525338441793506893773071309861318877437166936045812688616400481337166238280678215527481201482046373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G007082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G007082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G007082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G007082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((42711782489 : Int) * 1099511627776 - (1366777039647 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G007082P04LogUp - q11EdgeS004G007082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1366777039647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1366777039647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1366777039647 : Int) = (1 : Int) * 1099511627776 * (1366777039647 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G007082P04LogUp - q11EdgeS004G007082P04LogDown) / q11EdgeS004G007082P04LogDown) = N3.frac (1) (1366777039647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (10164550544249197802379387704366243899341615920282375970380678154188768214717921672274382863939066287330353045640118962801953883643960850865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (61717805802771979133773000686082867138665100121261461738181525338441793506893773071309861318877437166936045812688616400481337166238280678215527481201482046373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10183437957457376557072545113203673077879741520008141186799951680842895928637472556766127117614777132544447559093621706079420632429316311905562034398244537651691520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2211697803958324742740892262619342866940827951679072279421969740622254743487124592664238535115226192435599865522446180876976467642327631512 : Int) * 61717805802771979133773000686082867138665100121261461738181525338441793506893773071309861318877437166936045812688616400481337166238280678215527481201482046373888 - (35502248272540934038711668782880175298167058526598108966412212752622382444455060688711936062500422007750966745141962864445176354696450678921208420511 : Int) * 10164550544249197802379387704366243899341615920282375970380678154188768214717921672274382863939066287330353045640118962801953883643960850865) * (10183437957457376557072545113203673077879741520008141186799951680842895928637472556766127117614777132544447559093621706079420632429316311905562034398244537651691520 : Int) = (2215807503651743440266406975400771679923698035619968280981920948771250855098347972445880028793697571021540027502514460075196409931397424014493694365924747139408261 : Int) * 10164550544249197802379387704366243899341615920282375970380678154188768214717921672274382863939066287330353045640118962801953883643960850865 * 61717805802771979133773000686082867138665100121261461738181525338441793506893773071309861318877437166936045812688616400481337166238280678215527481201482046373888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogP6) / ((1 : Rat) - (q11EdgeS004G007082P04LogY ^ 2))))) = N3.frac (2215807503651743440266406975400771679923698035619968280981920948771250855098347972445880028793697571021540027502514460075196409931397424014493694365924747139408261) (10183437957457376557072545113203673077879741520008141186799951680842895928637472556766127117614777132544447559093621706079420632429316311905562034398244537651691520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G007082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (10183437957457376557072545113203673077879741520008141186799951680842895928637472556766127117614777132544447559093621706079420632429316311905562034398244537651691520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (971168323274362235743765364952437694347356941223920935325617950519837944854495292355168067704656327490277057561266108138982833140308028402858928146194890752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2215807503651743440266406975400771679923698035619968280981920948771250855098347972445880028793697571021540027502514460075196409931397424014493694365924747139408261 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 10183437957457376557072545113203673077879741520008141186799951680842895928637472556766127117614777132544447559093621706079420632429316311905562034398244537651691520) * (971168323274362235743765364952437694347356941223920935325617950519837944854495292355168067704656327490277057561266108138982833140308028402858928146194890752000000000000000000000 : Int) = (884478455760045269872345340240454375517509771640473320521459693306492302997314253771109588805118924384190636657737580357832343637026137441784075877748123130559453521244060014709 : Int) * 10183437957457376557072545113203673077879741520008141186799951680842895928637472556766127117614777132544447559093621706079420632429316311905562034398244537651691520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogP6) / ((1 : Rat) - (q11EdgeS004G007082P04LogY ^ 2))))) + ((q11EdgeS004G007082P04LogK : Rat) * L2.lo)) = N3.frac (884478455760045269872345340240454375517509771640473320521459693306492302997314253771109588805118924384190636657737580357832343637026137441784075877748123130559453521244060014709) (971168323274362235743765364952437694347356941223920935325617950519837944854495292355168067704656327490277057561266108138982833140308028402858928146194890752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (10164550544249197802379387704366243899341615920282375970380678154188768214717921672274382863939066287330353045640118962801953883643960850865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (61717805802771979133773000686082867138665100121261461738181525338441793506893773071309861318877437166936045812688616400481337166238280678215527481201482046373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10183437957457376557072545113203673077879741520008141186799951680842895928637472556766127117614777132544447559093621706079420632429316311905562034398244537651691520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2211697803958324742740892262619342866940827951679072279421969740622254743487124592664238535115226192435599865522446180876976467642327631512 : Int) * 61717805802771979133773000686082867138665100121261461738181525338441793506893773071309861318877437166936045812688616400481337166238280678215527481201482046373888 + (35502248272540934038711668782880175298167058526598108966412212752622382444455060688711936062500422007750966745141962864445176354696450678921208420511 : Int) * 10164550544249197802379387704366243899341615920282375970380678154188768214717921672274382863939066287330353045640118962801953883643960850865) * (10183437957457376557072545113203673077879741520008141186799951680842895928637472556766127117614777132544447559093621706079420632429316311905562034398244537651691520 : Int) = (2215807503663459182196345483633546530622048493468363410295698324730166885306713358652550198820972509922165166765072279101093257676664332211543523089968745918176891 : Int) * 10164550544249197802379387704366243899341615920282375970380678154188768214717921672274382863939066287330353045640118962801953883643960850865 * 61717805802771979133773000686082867138665100121261461738181525338441793506893773071309861318877437166936045812688616400481337166238280678215527481201482046373888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogP6) / ((1 : Rat) - (q11EdgeS004G007082P04LogY ^ 2))))) = N3.frac (2215807503663459182196345483633546530622048493468363410295698324730166885306713358652550198820972509922165166765072279101093257676664332211543523089968745918176891) (10183437957457376557072545113203673077879741520008141186799951680842895928637472556766127117614777132544447559093621706079420632429316311905562034398244537651691520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (10183437957457376557072545113203673077879741520008141186799951680842895928637472556766127117614777132544447559093621706079420632429316311905562034398244537651691520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1366777039647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (10183437957457376557072545113203673077879741520008141186799951680842895928637472556766127117614777132544447559093621706079420632429316311905562034398244537651691520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2215807503663459182196345483633546530622048493468363410295698324730166885306713358652550198820972509922165166765072279101093257676664332211543523089968745918176891 : Int) * 1366777039647 + (1 : Int) * 10183437957457376557072545113203673077879741520008141186799951680842895928637472556766127117614777132544447559093621706079420632429316311905562034398244537651691520) * (10183437957457376557072545113203673077879741520008141186799951680842895928637472556766127117614777132544447559093621706079420632429316311905562034398244537651691520 : Int) = (2215807503670909876539358058427864105649207112596518163372503572368005609973173929087577446513347226396055489101645720036202941957118106283889293955013142003261051 : Int) * 10183437957457376557072545113203673077879741520008141186799951680842895928637472556766127117614777132544447559093621706079420632429316311905562034398244537651691520 * 1366777039647 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogP6) / ((1 : Rat) - (q11EdgeS004G007082P04LogY ^ 2))))) + ((q11EdgeS004G007082P04LogUp - q11EdgeS004G007082P04LogDown) / q11EdgeS004G007082P04LogDown)) = N3.frac (2215807503670909876539358058427864105649207112596518163372503572368005609973173929087577446513347226396055489101645720036202941957118106283889293955013142003261051) (10183437957457376557072545113203673077879741520008141186799951680842895928637472556766127117614777132544447559093621706079420632429316311905562034398244537651691520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G007082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (10183437957457376557072545113203673077879741520008141186799951680842895928637472556766127117614777132544447559093621706079420632429316311905562034398244537651691520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (971168323274362235743765364952437694347356941223920935325617950519837944854495292355168067704656327490277057561266108138982833140308028402858928146194890752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2215807503670909876539358058427864105649207112596518163372503572368005609973173929087577446513347226396055489101645720036202941957118106283889293955013142003261051 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 10183437957457376557072545113203673077879741520008141186799951680842895928637472556766127117614777132544447559093621706079420632429316311905562034398244537651691520) * (971168323274362235743765364952437694347356941223920935325617950519837944854495292355168067704656327490277057561266108138982833140308028402858928146194890752000000000000000000000 : Int) = (884478455761873123674371566378049533358484734074264820180851322059845698083757764620350875430817693756299247642229504366540437240619420520499879045236002995801300753528438499211 : Int) * 10183437957457376557072545113203673077879741520008141186799951680842895928637472556766127117614777132544447559093621706079420632429316311905562034398244537651691520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogP6) / ((1 : Rat) - (q11EdgeS004G007082P04LogY ^ 2))))) + ((q11EdgeS004G007082P04LogUp - q11EdgeS004G007082P04LogDown) / q11EdgeS004G007082P04LogDown)) + ((q11EdgeS004G007082P04LogK : Rat) * L2.hi)) = N3.frac (884478455761873123674371566378049533358484734074264820180851322059845698083757764620350875430817693756299247642229504366540437240619420520499879045236002995801300753528438499211) (971168323274362235743765364952437694347356941223920935325617950519837944854495292355168067704656327490277057561266108138982833140308028402858928146194890752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (971168323274362235743765364952437694347356941223920935325617950519837944854495292355168067704656327490277057561266108138982833140308028402858928146194890752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1001365389829 : Int) * 971168323274362235743765364952437694347356941223920935325617950519837944854495292355168067704656327490277057561266108138982833140308028402858928146194890752000000000000000000000 ≤ (884478455760045269872345340240454375517509771640473320521459693306492302997314253771109588805118924384190636657737580357832343637026137441784075877748123130559453521244060014709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 322144023880034342684319827143698221902234707438216454377526890264115807801254868912486775150930359794514737289630284164195367706674864651187759725754749280071423343727092957184 rfl
  have hInt114 : (884478455760045269872345340240454375517509771640473320521459693306492302997314253771109588805118924384190636657737580357832343637026137441784075877748123130559453521244060014709 : Int) * 1099511627776 < ((1001365389829 : Int)+1) * 971168323274362235743765364952437694347356941223920935325617950519837944854495292355168067704656327490277057561266108138982833140308028402858928146194890752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 649024299394327893059445537808739472445122233785704480948091060255722137053240423442681292553725967695762320271635823974787465433633163751671168420440141471928576656272907042815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogP6) / ((1 : Rat) - (q11EdgeS004G007082P04LogY ^ 2))))) + ((q11EdgeS004G007082P04LogK : Rat) * L2.lo))) = N3.frac (1001365389829) 1099511627776 := root129_rdn_cert (1001365389829 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (971168323274362235743765364952437694347356941223920935325617950519837944854495292355168067704656327490277057561266108138982833140308028402858928146194890752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1001365389832 : Int)-1) * 971168323274362235743765364952437694347356941223920935325617950519837944854495292355168067704656327490277057561266108138982833140308028402858928146194890752000000000000000000000 < (884478455761873123674371566378049533358484734074264820180851322059845698083757764620350875430817693756299247642229504366540437240619420520499879045236002995801300753528438499211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389553886533716218786318445064853529646063242880213880193768039295984762613867476608782985508770021839029881307829264798854061964828288225285454816563942058188789774993101684735 rfl
  have hInt118 : (884478455761873123674371566378049533358484734074264820180851322059845698083757764620350875430817693756299247642229504366540437240619420520499879045236002995801300753528438499211 : Int) * 1099511627776 ≤ (1001365389832 : Int) * 971168323274362235743765364952437694347356941223920935325617950519837944854495292355168067704656327490277057561266108138982833140308028402858928146194890752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581614436740646016957446919887584164701293698343707055131849911223853182240627815746385082195886305651247176253436843340128771175479740177573473329630948693811210225006898315264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogP6) / ((1 : Rat) - (q11EdgeS004G007082P04LogY ^ 2))))) + ((q11EdgeS004G007082P04LogUp - q11EdgeS004G007082P04LogDown) / q11EdgeS004G007082P04LogDown)) + ((q11EdgeS004G007082P04LogK : Rat) * L2.hi))) = N3.frac (1001365389832) 1099511627776 := root129_rup_cert (1001365389832 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G007082P04LogPositive.lo = N3.frac (1001365389829) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G007082P04LogPositive.hi = N3.frac (125170673729) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1001365389829 : Int) * 1099511627776 = (1001365389829 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogP6) / ((1 : Rat) - (q11EdgeS004G007082P04LogY ^ 2))))) + ((q11EdgeS004G007082P04LogK : Rat) * L2.lo))) = q11EdgeS004G007082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1001365389832 : Int) * 137438953472 = (125170673729 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P04LogY * q11EdgeS004G007082P04LogP6) / ((1 : Rat) - (q11EdgeS004G007082P04LogY ^ 2))))) + ((q11EdgeS004G007082P04LogUp - q11EdgeS004G007082P04LogDown) / q11EdgeS004G007082P04LogDown)) + ((q11EdgeS004G007082P04LogK : Rat) * L2.hi))) = q11EdgeS004G007082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G007082P04LogValue : QI := ⟨((1001365389829 : Rat) / 1099511627776), ((125170673729 : Rat) / 137438953472)⟩
theorem q11EdgeS004G007082P04LogValue_exact : logI q11EdgeS004G007082P04LogArgument = q11EdgeS004G007082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G007082P04LogArgument q11EdgeS004G007082P04LogK q11EdgeS004G007082P04LogPositive q11EdgeS004G007082P04LogValue q11EdgeS004G007082P04LogK_exact q11EdgeS004G007082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P04LogArgument = N3.frac (118151869810400042294668233820793272308281) (47523974624823898854523964213232025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (47523974624823898854523964213232025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47523974624823898854523964213232024999999 rfl
  have hInt7 : (0 : Int) * 47523974624823898854523964213232025000000 < (118151869810400042294668233820793272308281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118151869810400042294668233820793272308280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G007082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082P04LogPositive.lo = N3.frac (1001365389829) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G007082P04LogPositive.hi = N3.frac (125170673729) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G007082P04LogValue.lo = N3.frac (1001365389829) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G007082P04LogValue.hi = N3.frac (125170673729) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1001365389829 : Int) * 1099511627776 = (1001365389829 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G007082P04LogPositive.lo = q11EdgeS004G007082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125170673729 : Int) * 137438953472 = (125170673729 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G007082P04LogPositive.hi = q11EdgeS004G007082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G007082P04AtanMagnitude : Rat := ((315076452391597650091 : Rat) / 137399777870000000000)
def q11EdgeS004G007082P04AtanReduced : Rat := ((137399777870000000000 : Rat) / 315076452391597650091)
def q11EdgeS004G007082P04AtanRatio : Rat := ((-40276896651597650091 : Rat) / 767552682653195300182)
def q11EdgeS004G007082P04AtanDown : Rat := ((-28848128083 : Rat) / 549755813888)
def q11EdgeS004G007082P04AtanUp : Rat := ((-57696256165 : Rat) / 1099511627776)
def q11EdgeS004G007082P04AtanIndex : Nat := 2
theorem q11EdgeS004G007082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G007082P04AtanArgument = q11EdgeS004G007082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G007082P04AtanArgument = N3.frac (315076452391597650091) (137399777870000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (0 : Int) * 137399777870000000000 ≤ (315076452391597650091 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315076452391597650091 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G007082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G007082P04AtanMagnitude = N3.frac (315076452391597650091) (137399777870000000000) := rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315076452391597650091 : Int) * 137399777870000000000 = (315076452391597650091 : Int) * 137399777870000000000 := rfl
  have hBridge11 : q11EdgeS004G007082P04AtanArgument = q11EdgeS004G007082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G007082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G007082P04AtanMagnitude = q11EdgeS004G007082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G007082P04AtanMagnitude = N3.frac (315076452391597650091) (137399777870000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (1 : Int) * 137399777870000000000 < (315076452391597650091 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177676674521597650090 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G007082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (315076452391597650091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315076452391597650091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 137399777870000000000 * (315076452391597650091 : Int) = (137399777870000000000 : Int) * 1 * (315076452391597650091 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G007082P04AtanMagnitude) = N3.frac (137399777870000000000) (315076452391597650091) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G007082P04AtanReduced = N3.frac (137399777870000000000) (315076452391597650091) := rfl
  have hInt14 : (315076452391597650091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (315076452391597650091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (137399777870000000000 : Int) * 315076452391597650091 = (137399777870000000000 : Int) * 315076452391597650091 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G007082P04AtanMagnitude) = q11EdgeS004G007082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G007082P04AtanIndex_exact : atIdx q11EdgeS004G007082P04AtanReduced = q11EdgeS004G007082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G007082P04AtanReduced = N3.frac (137399777870000000000) (315076452391597650091) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (315076452391597650091 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315076452391597650090 rfl
  have hInt12 : (1 : Int) * 315076452391597650091 ≤ (137399777870000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 784121770568402349909 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (315076452391597650091 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315076452391597650090 rfl
  have hInt24 : (3 : Int) * 315076452391597650091 ≤ (137399777870000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153968865785207049727 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (315076452391597650091 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315076452391597650090 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (137399777870000000000 : Int) * 8 < (5 : Int) * 315076452391597650091 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 476184038997988250454 rfl
  have hBridge37 : q11EdgeS004G007082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G007082P04AtanIndex]
theorem q11EdgeS004G007082P04AtanRatio_exact : (q11EdgeS004G007082P04AtanReduced - (q11EdgeS004G007082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G007082P04AtanReduced * ((q11EdgeS004G007082P04AtanIndex : Rat) / 4)) = q11EdgeS004G007082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G007082P04AtanReduced = N3.frac (137399777870000000000) (315076452391597650091) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G007082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G007082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G007082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G007082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (315076452391597650091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (630152904783195300182 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((137399777870000000000 : Int) * 2 - (1 : Int) * 315076452391597650091) * (630152904783195300182 : Int) = (-40276896651597650091 : Int) * 315076452391597650091 * 2 := rfl
  have hBridge16 : (q11EdgeS004G007082P04AtanReduced - ((q11EdgeS004G007082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-40276896651597650091) (630152904783195300182) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (315076452391597650091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (315076452391597650091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137399777870000000000 : Int) * (1 : Int) * (315076452391597650091 : Int) = (68699888935000000000 : Int) * 315076452391597650091 * 2 := rfl
  have hBridge22 : (q11EdgeS004G007082P04AtanReduced * ((q11EdgeS004G007082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (68699888935000000000) (315076452391597650091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (315076452391597650091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (315076452391597650091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 315076452391597650091 + (68699888935000000000 : Int) * 1) * (315076452391597650091 : Int) = (383776341326597650091 : Int) * 1 * 315076452391597650091 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G007082P04AtanReduced * ((q11EdgeS004G007082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (383776341326597650091) (315076452391597650091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (630152904783195300182 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (315076452391597650091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (767552682653195300182 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (383776341326597650091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-40276896651597650091 : Int) * 315076452391597650091 * (767552682653195300182 : Int) = (-40276896651597650091 : Int) * 630152904783195300182 * (383776341326597650091 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082P04AtanReduced - ((q11EdgeS004G007082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082P04AtanReduced * ((q11EdgeS004G007082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-40276896651597650091) (767552682653195300182) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G007082P04AtanRatio = N3.frac (-40276896651597650091) (767552682653195300182) := rfl
  have hInt35 : (767552682653195300182 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (767552682653195300182 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-40276896651597650091 : Int) * 767552682653195300182 = (-40276896651597650091 : Int) * 767552682653195300182 := rfl
  have hBridge38 : ((q11EdgeS004G007082P04AtanReduced - ((q11EdgeS004G007082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082P04AtanReduced * ((q11EdgeS004G007082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G007082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G007082P04AtanDown_exact : rdn q11EdgeS004G007082P04AtanRatio = q11EdgeS004G007082P04AtanDown := by
  have hBridge1 : q11EdgeS004G007082P04AtanRatio = N3.frac (-40276896651597650091) (767552682653195300182) := rfl
  have hInt2 : 0 < (767552682653195300182 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-57696256166 : Int) * 767552682653195300182 ≤ (-40276896651597650091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95404375156053894596 rfl
  have hInt4 : (-40276896651597650091 : Int) * 1099511627776 < ((-57696256166 : Int)+1) * 767552682653195300182 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 672148307497141405585 rfl
  have hBridge5 : (rdn q11EdgeS004G007082P04AtanRatio) = N3.frac (-57696256166) 1099511627776 := root129_rdn_cert (-57696256166 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082P04AtanDown = N3.frac (-28848128083) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57696256166 : Int) * 549755813888 = (-28848128083 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G007082P04AtanRatio) = q11EdgeS004G007082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G007082P04AtanUp_exact : rup q11EdgeS004G007082P04AtanRatio = q11EdgeS004G007082P04AtanUp := by
  have hBridge1 : q11EdgeS004G007082P04AtanRatio = N3.frac (-40276896651597650091) (767552682653195300182) := rfl
  have hInt2 : 0 < (767552682653195300182 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-57696256165 : Int)-1) * 767552682653195300182 < (-40276896651597650091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95404375156053894595 rfl
  have hInt4 : (-40276896651597650091 : Int) * 1099511627776 ≤ (-57696256165 : Int) * 767552682653195300182 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 672148307497141405586 rfl
  have hBridge5 : (rup q11EdgeS004G007082P04AtanRatio) = N3.frac (-57696256165) 1099511627776 := root129_rup_cert (-57696256165 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082P04AtanUp = N3.frac (-57696256165) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57696256165 : Int) * 1099511627776 = (-57696256165 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G007082P04AtanRatio) = q11EdgeS004G007082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G007082P04AtanH0 : Rat := ((8729782089909553674671523530236638775907176203492494673830724219327211969641946675013336465043540261490349000597029300717 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G007082P04AtanH1 : Rat := ((9621082379170656884146984815362070479436577111821808817840909790443704414509781668107647228760987 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G007082P04AtanH2 : Rat := ((19094092529319023629543918579919793367490798896598404468498738255616811037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G007082P04AtanH3 : Rat := ((9023717865995028264274813028196506680110001937455 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G007082P04AtanH4 : Rat := ((3317056073495191671147983 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G007082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082P04AtanP1 : Rat := ((832214493893173254889 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G007082P04AtanP2 : Rat := ((692580963845870504754976275803010562402321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G007082P04AtanP3 : Rat := ((576375916307037246010693660648034114742242749244380494698197369 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G007082P04AtanP4 : Rat := ((479668391481674987228492007090043649628602418528778902100712683198241868790666187041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G007082P04AtanP5 : Rat := ((399186987653474646774199680575482792355271751878365058070288135294419902265775176370606369675084841693449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G007082P04AtanP6 : Rat := ((332209196898776803925333679340638853197794831167243971554196917414365815836217064081073440267353839211190434378920138078522161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G007082P04AtanH6_exact : hsum (-q11EdgeS004G007082P04AtanDown ^ 2) 6 0 = q11EdgeS004G007082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G007082P04AtanDown = N3.frac (-28848128083) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28848128083 : Int) * (-28848128083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (832214493893173254889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P04AtanDown ^ 2) = (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) := pow_two q11EdgeS004G007082P04AtanDown
  have hBridge8 : (q11EdgeS004G007082P04AtanDown ^ 2) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P04AtanDown ^ 2)) = N3.frac (-832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G007082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G007082P04AtanH5_exact : hsum (-q11EdgeS004G007082P04AtanDown ^ 2) 5 1 = q11EdgeS004G007082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G007082P04AtanDown = N3.frac (-28848128083) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28848128083 : Int) * (-28848128083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (832214493893173254889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P04AtanDown ^ 2) = (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) := pow_two q11EdgeS004G007082P04AtanDown
  have hBridge8 : (q11EdgeS004G007082P04AtanDown ^ 2) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P04AtanDown ^ 2)) = N3.frac (-832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-832214493893173254889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P04AtanDown ^ 2)) * q11EdgeS004G007082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082P04AtanDown ^ 2)) * q11EdgeS004G007082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082P04AtanDown ^ 2)) * q11EdgeS004G007082P04AtanH6)) = q11EdgeS004G007082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P04AtanDown ^ 2) 5 0 q11EdgeS004G007082P04AtanH6 q11EdgeS004G007082P04AtanH5 q11EdgeS004G007082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_89df2a4bd22d948f : q11EdgeS004G007082P04AtanH4 = N3.frac (3317056073495191671147983) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G007082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P04AtanH4_exact : hsum (-q11EdgeS004G007082P04AtanDown ^ 2) 4 2 = q11EdgeS004G007082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G007082P04AtanDown = N3.frac (-28848128083) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28848128083 : Int) * (-28848128083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (832214493893173254889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P04AtanDown ^ 2) = (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) := pow_two q11EdgeS004G007082P04AtanDown
  have hBridge8 : (q11EdgeS004G007082P04AtanDown ^ 2) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P04AtanDown ^ 2)) = N3.frac (-832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P04AtanH4 = N3.frac (3317056073495191671147983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_89df2a4bd22d948f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-832214493893173254889 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-832214493893173254889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P04AtanDown ^ 2)) * q11EdgeS004G007082P04AtanH5) = N3.frac (-832214493893173254889) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-832214493893173254889 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317056073495191671147983 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082P04AtanDown ^ 2)) * q11EdgeS004G007082P04AtanH5)) = N3.frac (3317056073495191671147983) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317056073495191671147983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317056073495191671147983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082P04AtanDown ^ 2)) * q11EdgeS004G007082P04AtanH5)) = q11EdgeS004G007082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P04AtanDown ^ 2) 4 1 q11EdgeS004G007082P04AtanH5 q11EdgeS004G007082P04AtanH4 q11EdgeS004G007082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_efe43da614119f8b : q11EdgeS004G007082P04AtanH3 = N3.frac (9023717865995028264274813028196506680110001937455) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G007082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P04AtanH3_exact : hsum (-q11EdgeS004G007082P04AtanDown ^ 2) 3 3 = q11EdgeS004G007082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G007082P04AtanDown = N3.frac (-28848128083) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28848128083 : Int) * (-28848128083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (832214493893173254889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P04AtanDown ^ 2) = (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) := pow_two q11EdgeS004G007082P04AtanDown
  have hBridge8 : (q11EdgeS004G007082P04AtanDown ^ 2) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P04AtanDown ^ 2)) = N3.frac (-832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P04AtanH3 = N3.frac (9023717865995028264274813028196506680110001937455) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_efe43da614119f8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P04AtanH4 = N3.frac (3317056073495191671147983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_89df2a4bd22d948f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-832214493893173254889 : Int) * (3317056073495191671147983 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2760502141419077444355267747927786287297238887 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P04AtanDown ^ 2)) * q11EdgeS004G007082P04AtanH4) = N3.frac (-2760502141419077444355267747927786287297238887) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2760502141419077444355267747927786287297238887 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9023717865995028264274813028196506680110001937455 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082P04AtanDown ^ 2)) * q11EdgeS004G007082P04AtanH4)) = N3.frac (9023717865995028264274813028196506680110001937455) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9023717865995028264274813028196506680110001937455 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9023717865995028264274813028196506680110001937455 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082P04AtanDown ^ 2)) * q11EdgeS004G007082P04AtanH4)) = q11EdgeS004G007082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P04AtanDown ^ 2) 3 2 q11EdgeS004G007082P04AtanH4 q11EdgeS004G007082P04AtanH3 q11EdgeS004G007082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9cbaa6147854c24a : q11EdgeS004G007082P04AtanH2 = N3.frac (19094092529319023629543918579919793367490798896598404468498738255616811037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G007082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P04AtanH2_exact : hsum (-q11EdgeS004G007082P04AtanDown ^ 2) 2 4 = q11EdgeS004G007082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G007082P04AtanDown = N3.frac (-28848128083) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28848128083 : Int) * (-28848128083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (832214493893173254889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P04AtanDown ^ 2) = (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) := pow_two q11EdgeS004G007082P04AtanDown
  have hBridge8 : (q11EdgeS004G007082P04AtanDown ^ 2) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P04AtanDown ^ 2)) = N3.frac (-832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P04AtanH2 = N3.frac (19094092529319023629543918579919793367490798896598404468498738255616811037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9cbaa6147854c24a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P04AtanH3 = N3.frac (9023717865995028264274813028196506680110001937455) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_efe43da614119f8b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-832214493893173254889 : Int) * (9023717865995028264274813028196506680110001937455 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-7509668796883837845044934062424237340735034851581412482355778550967495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P04AtanDown ^ 2)) * q11EdgeS004G007082P04AtanH3) = N3.frac (-7509668796883837845044934062424237340735034851581412482355778550967495) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-7509668796883837845044934062424237340735034851581412482355778550967495 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19094092529319023629543918579919793367490798896598404468498738255616811037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082P04AtanDown ^ 2)) * q11EdgeS004G007082P04AtanH3)) = N3.frac (19094092529319023629543918579919793367490798896598404468498738255616811037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19094092529319023629543918579919793367490798896598404468498738255616811037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19094092529319023629543918579919793367490798896598404468498738255616811037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082P04AtanDown ^ 2)) * q11EdgeS004G007082P04AtanH3)) = q11EdgeS004G007082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P04AtanDown ^ 2) 2 3 q11EdgeS004G007082P04AtanH3 q11EdgeS004G007082P04AtanH2 q11EdgeS004G007082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2f1315c07245e7ef : q11EdgeS004G007082P04AtanH1 = N3.frac (9621082379170656884146984815362070479436577111821808817840909790443704414509781668107647228760987) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G007082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P04AtanH1_exact : hsum (-q11EdgeS004G007082P04AtanDown ^ 2) 1 5 = q11EdgeS004G007082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G007082P04AtanDown = N3.frac (-28848128083) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28848128083 : Int) * (-28848128083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (832214493893173254889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P04AtanDown ^ 2) = (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) := pow_two q11EdgeS004G007082P04AtanDown
  have hBridge8 : (q11EdgeS004G007082P04AtanDown ^ 2) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P04AtanDown ^ 2)) = N3.frac (-832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P04AtanH1 = N3.frac (9621082379170656884146984815362070479436577111821808817840909790443704414509781668107647228760987) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2f1315c07245e7ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P04AtanH2 = N3.frac (19094092529319023629543918579919793367490798896598404468498738255616811037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9cbaa6147854c24a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-832214493893173254889 : Int) * (19094092529319023629543918579919793367490798896598404468498738255616811037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-15890380550636651658679523020088475118593682404495671568594338597950988914592688441263749409893 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P04AtanDown ^ 2)) * q11EdgeS004G007082P04AtanH2) = N3.frac (-15890380550636651658679523020088475118593682404495671568594338597950988914592688441263749409893) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-15890380550636651658679523020088475118593682404495671568594338597950988914592688441263749409893 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9621082379170656884146984815362070479436577111821808817840909790443704414509781668107647228760987 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082P04AtanDown ^ 2)) * q11EdgeS004G007082P04AtanH2)) = N3.frac (9621082379170656884146984815362070479436577111821808817840909790443704414509781668107647228760987) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9621082379170656884146984815362070479436577111821808817840909790443704414509781668107647228760987 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9621082379170656884146984815362070479436577111821808817840909790443704414509781668107647228760987 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082P04AtanDown ^ 2)) * q11EdgeS004G007082P04AtanH2)) = q11EdgeS004G007082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P04AtanDown ^ 2) 1 4 q11EdgeS004G007082P04AtanH2 q11EdgeS004G007082P04AtanH1 q11EdgeS004G007082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0b7729d008479134 : q11EdgeS004G007082P04AtanH0 = N3.frac (8729782089909553674671523530236638775907176203492494673830724219327211969641946675013336465043540261490349000597029300717) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G007082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P04AtanH0_exact : hsum (-q11EdgeS004G007082P04AtanDown ^ 2) 0 6 = q11EdgeS004G007082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G007082P04AtanDown = N3.frac (-28848128083) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28848128083 : Int) * (-28848128083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (832214493893173254889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P04AtanDown ^ 2) = (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) := pow_two q11EdgeS004G007082P04AtanDown
  have hBridge8 : (q11EdgeS004G007082P04AtanDown ^ 2) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P04AtanDown ^ 2)) = N3.frac (-832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P04AtanH0 = N3.frac (8729782089909553674671523530236638775907176203492494673830724219327211969641946675013336465043540261490349000597029300717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0b7729d008479134
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P04AtanH1 = N3.frac (9621082379170656884146984815362070479436577111821808817840909790443704414509781668107647228760987) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2f1315c07245e7ef
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-832214493893173254889 : Int) * (9621082379170656884146984815362070479436577111821808817840909790443704414509781668107647228760987 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-8006804202886035443476402371209021507306777125922779253489325998319290405274750173891219639738631014928822533410215443 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P04AtanDown ^ 2)) * q11EdgeS004G007082P04AtanH1) = N3.frac (-8006804202886035443476402371209021507306777125922779253489325998319290405274750173891219639738631014928822533410215443) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-8006804202886035443476402371209021507306777125922779253489325998319290405274750173891219639738631014928822533410215443 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8729782089909553674671523530236638775907176203492494673830724219327211969641946675013336465043540261490349000597029300717 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082P04AtanDown ^ 2)) * q11EdgeS004G007082P04AtanH1)) = N3.frac (8729782089909553674671523530236638775907176203492494673830724219327211969641946675013336465043540261490349000597029300717) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8729782089909553674671523530236638775907176203492494673830724219327211969641946675013336465043540261490349000597029300717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8729782089909553674671523530236638775907176203492494673830724219327211969641946675013336465043540261490349000597029300717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082P04AtanDown ^ 2)) * q11EdgeS004G007082P04AtanH1)) = q11EdgeS004G007082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P04AtanDown ^ 2) 0 5 q11EdgeS004G007082P04AtanH1 q11EdgeS004G007082P04AtanH0 q11EdgeS004G007082P04AtanH1_exact hBridge33
theorem q11EdgeS004G007082P04AtanP0_exact : (q11EdgeS004G007082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G007082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G007082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7b85f9c15a7d7d35 : q11EdgeS004G007082P04AtanP1 = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G007082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P04AtanP1_exact : (q11EdgeS004G007082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G007082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G007082P04AtanP1 = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7b85f9c15a7d7d35
  have hBridge2 : q11EdgeS004G007082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082P04AtanDown = N3.frac (-28848128083) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28848128083 : Int) * (-28848128083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (832214493893173254889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P04AtanDown ^ 2) = (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) := pow_two q11EdgeS004G007082P04AtanDown
  have hBridge10 : (q11EdgeS004G007082P04AtanDown ^ 2) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (832214493893173254889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (832214493893173254889 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P04AtanP0 * (q11EdgeS004G007082P04AtanDown ^ 2)) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (832214493893173254889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (832214493893173254889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P04AtanP0 * (q11EdgeS004G007082P04AtanDown ^ 2)) = q11EdgeS004G007082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P04AtanDown ^ 2) 0 q11EdgeS004G007082P04AtanP0 q11EdgeS004G007082P04AtanP1 q11EdgeS004G007082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ce279e6dfd5b75d1 : q11EdgeS004G007082P04AtanP2 = N3.frac (692580963845870504754976275803010562402321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G007082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P04AtanP2_exact : (q11EdgeS004G007082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G007082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G007082P04AtanP2 = N3.frac (692580963845870504754976275803010562402321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ce279e6dfd5b75d1
  have hBridge2 : q11EdgeS004G007082P04AtanP1 = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7b85f9c15a7d7d35
  have hBridge3 : q11EdgeS004G007082P04AtanDown = N3.frac (-28848128083) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28848128083 : Int) * (-28848128083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (832214493893173254889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P04AtanDown ^ 2) = (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) := pow_two q11EdgeS004G007082P04AtanDown
  have hBridge10 : (q11EdgeS004G007082P04AtanDown ^ 2) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (832214493893173254889 : Int) * (832214493893173254889 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (692580963845870504754976275803010562402321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P04AtanP1 * (q11EdgeS004G007082P04AtanDown ^ 2)) = N3.frac (692580963845870504754976275803010562402321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (692580963845870504754976275803010562402321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (692580963845870504754976275803010562402321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P04AtanP1 * (q11EdgeS004G007082P04AtanDown ^ 2)) = q11EdgeS004G007082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P04AtanDown ^ 2) 1 q11EdgeS004G007082P04AtanP1 q11EdgeS004G007082P04AtanP2 q11EdgeS004G007082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_757e630270359ac0 : q11EdgeS004G007082P04AtanP3 = N3.frac (576375916307037246010693660648034114742242749244380494698197369) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G007082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P04AtanP3_exact : (q11EdgeS004G007082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G007082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G007082P04AtanP3 = N3.frac (576375916307037246010693660648034114742242749244380494698197369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_757e630270359ac0
  have hBridge2 : q11EdgeS004G007082P04AtanP2 = N3.frac (692580963845870504754976275803010562402321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ce279e6dfd5b75d1
  have hBridge3 : q11EdgeS004G007082P04AtanDown = N3.frac (-28848128083) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28848128083 : Int) * (-28848128083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (832214493893173254889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P04AtanDown ^ 2) = (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) := pow_two q11EdgeS004G007082P04AtanDown
  have hBridge10 : (q11EdgeS004G007082P04AtanDown ^ 2) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (692580963845870504754976275803010562402321 : Int) * (832214493893173254889 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (576375916307037246010693660648034114742242749244380494698197369 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P04AtanP2 * (q11EdgeS004G007082P04AtanDown ^ 2)) = N3.frac (576375916307037246010693660648034114742242749244380494698197369) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (576375916307037246010693660648034114742242749244380494698197369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (576375916307037246010693660648034114742242749244380494698197369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P04AtanP2 * (q11EdgeS004G007082P04AtanDown ^ 2)) = q11EdgeS004G007082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P04AtanDown ^ 2) 2 q11EdgeS004G007082P04AtanP2 q11EdgeS004G007082P04AtanP3 q11EdgeS004G007082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_94e31bb05e16d8d1 : q11EdgeS004G007082P04AtanP4 = N3.frac (479668391481674987228492007090043649628602418528778902100712683198241868790666187041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G007082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P04AtanP4_exact : (q11EdgeS004G007082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G007082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G007082P04AtanP4 = N3.frac (479668391481674987228492007090043649628602418528778902100712683198241868790666187041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_94e31bb05e16d8d1
  have hBridge2 : q11EdgeS004G007082P04AtanP3 = N3.frac (576375916307037246010693660648034114742242749244380494698197369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_757e630270359ac0
  have hBridge3 : q11EdgeS004G007082P04AtanDown = N3.frac (-28848128083) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28848128083 : Int) * (-28848128083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (832214493893173254889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P04AtanDown ^ 2) = (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) := pow_two q11EdgeS004G007082P04AtanDown
  have hBridge10 : (q11EdgeS004G007082P04AtanDown ^ 2) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (576375916307037246010693660648034114742242749244380494698197369 : Int) * (832214493893173254889 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (479668391481674987228492007090043649628602418528778902100712683198241868790666187041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P04AtanP3 * (q11EdgeS004G007082P04AtanDown ^ 2)) = N3.frac (479668391481674987228492007090043649628602418528778902100712683198241868790666187041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (479668391481674987228492007090043649628602418528778902100712683198241868790666187041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (479668391481674987228492007090043649628602418528778902100712683198241868790666187041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P04AtanP3 * (q11EdgeS004G007082P04AtanDown ^ 2)) = q11EdgeS004G007082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P04AtanDown ^ 2) 3 q11EdgeS004G007082P04AtanP3 q11EdgeS004G007082P04AtanP4 q11EdgeS004G007082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a21dc863a6ba6f60 : q11EdgeS004G007082P04AtanP5 = N3.frac (399186987653474646774199680575482792355271751878365058070288135294419902265775176370606369675084841693449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G007082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P04AtanP5_exact : (q11EdgeS004G007082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G007082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G007082P04AtanP5 = N3.frac (399186987653474646774199680575482792355271751878365058070288135294419902265775176370606369675084841693449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a21dc863a6ba6f60
  have hBridge2 : q11EdgeS004G007082P04AtanP4 = N3.frac (479668391481674987228492007090043649628602418528778902100712683198241868790666187041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_94e31bb05e16d8d1
  have hBridge3 : q11EdgeS004G007082P04AtanDown = N3.frac (-28848128083) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28848128083 : Int) * (-28848128083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (832214493893173254889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P04AtanDown ^ 2) = (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) := pow_two q11EdgeS004G007082P04AtanDown
  have hBridge10 : (q11EdgeS004G007082P04AtanDown ^ 2) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (479668391481674987228492007090043649628602418528778902100712683198241868790666187041 : Int) * (832214493893173254889 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (399186987653474646774199680575482792355271751878365058070288135294419902265775176370606369675084841693449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P04AtanP4 * (q11EdgeS004G007082P04AtanDown ^ 2)) = N3.frac (399186987653474646774199680575482792355271751878365058070288135294419902265775176370606369675084841693449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (399186987653474646774199680575482792355271751878365058070288135294419902265775176370606369675084841693449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (399186987653474646774199680575482792355271751878365058070288135294419902265775176370606369675084841693449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P04AtanP4 * (q11EdgeS004G007082P04AtanDown ^ 2)) = q11EdgeS004G007082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P04AtanDown ^ 2) 4 q11EdgeS004G007082P04AtanP4 q11EdgeS004G007082P04AtanP5 q11EdgeS004G007082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6abc8cccb12939ee : q11EdgeS004G007082P04AtanP6 = N3.frac (332209196898776803925333679340638853197794831167243971554196917414365815836217064081073440267353839211190434378920138078522161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G007082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P04AtanP6_exact : (q11EdgeS004G007082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G007082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G007082P04AtanP6 = N3.frac (332209196898776803925333679340638853197794831167243971554196917414365815836217064081073440267353839211190434378920138078522161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6abc8cccb12939ee
  have hBridge2 : q11EdgeS004G007082P04AtanP5 = N3.frac (399186987653474646774199680575482792355271751878365058070288135294419902265775176370606369675084841693449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a21dc863a6ba6f60
  have hBridge3 : q11EdgeS004G007082P04AtanDown = N3.frac (-28848128083) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28848128083 : Int) * (-28848128083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (832214493893173254889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P04AtanDown ^ 2) = (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanDown) := pow_two q11EdgeS004G007082P04AtanDown
  have hBridge10 : (q11EdgeS004G007082P04AtanDown ^ 2) = N3.frac (832214493893173254889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (399186987653474646774199680575482792355271751878365058070288135294419902265775176370606369675084841693449 : Int) * (832214493893173254889 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (332209196898776803925333679340638853197794831167243971554196917414365815836217064081073440267353839211190434378920138078522161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P04AtanP5 * (q11EdgeS004G007082P04AtanDown ^ 2)) = N3.frac (332209196898776803925333679340638853197794831167243971554196917414365815836217064081073440267353839211190434378920138078522161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (332209196898776803925333679340638853197794831167243971554196917414365815836217064081073440267353839211190434378920138078522161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (332209196898776803925333679340638853197794831167243971554196917414365815836217064081073440267353839211190434378920138078522161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P04AtanP5 * (q11EdgeS004G007082P04AtanDown ^ 2)) = q11EdgeS004G007082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P04AtanDown ^ 2) 5 q11EdgeS004G007082P04AtanP5 q11EdgeS004G007082P04AtanP6 q11EdgeS004G007082P04AtanP5_exact hBridge19
def q11EdgeS004G007082P04AtanSeries : QI := ⟨((-989473243382259273483964249223866472697593557210218107751040745421689788518789589988546756858958783369415620916465573015666394397352199466263024088826814587 : Rat) / (45045 * 2 ^ 507)), ((-989473243365093781843816915366563637621313801958398872200721637361347118171906012704510196859513042494050642202313305695938153516589835462346357472075407237 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G007082P04AtanShifted : QI := ⟨((740167536185545864408408746463068240808715809300754576414643619619698538476621016227892350792048390395679868379730870667674765345958006722301351333210002732308841786537589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((148033507237436578652155628505730982413618600624307255569912285136550637786943594864737224972508111711737306189405976236059949584248930231616542603713484378131597906929743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G007082P04AtanPositive : QI := ⟨((417429700244509147177262550885514097101260130184577670159769900573230054453893847825902568672508669330417889757807234076689787121310935378908451829358169531621451891218353 : Rat) / (859165191650390625 * 2 ^ 507)), ((2087148501224182764747681776953892124449683223765496175513283827542730914758955043641071409111444240726028539414734860629891160045032602055336449892274573428400205026789771 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G007082P04AtanValue : QI := ⟨((1274966275545 : Rat) / 1099511627776), ((1274966275547 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_918b3e2d11ca4dd4 : q11EdgeS004G007082P04AtanSeries.lo = N3.frac (-989473243382259273483964249223866472697593557210218107751040745421689788518789589988546756858958783369415620916465573015666394397352199466263024088826814587) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G007082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4b67c127f0881df : q11EdgeS004G007082P04AtanSeries.hi = N3.frac (-989473243365093781843816915366563637621313801958398872200721637361347118171906012704510196859513042494050642202313305695938153516589835462346357472075407237) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G007082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P04AtanSeries_exact : atser q11EdgeS004G007082P04AtanRatio = q11EdgeS004G007082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G007082P04AtanRatio q11EdgeS004G007082P04AtanDown q11EdgeS004G007082P04AtanUp q11EdgeS004G007082P04AtanH0 q11EdgeS004G007082P04AtanP6 q11EdgeS004G007082P04AtanSeries
    q11EdgeS004G007082P04AtanDown_exact q11EdgeS004G007082P04AtanUp_exact q11EdgeS004G007082P04AtanH0_exact q11EdgeS004G007082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P04AtanDown = N3.frac (-28848128083) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G007082P04AtanUp = N3.frac (-57696256165) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082P04AtanH0 = N3.frac (8729782089909553674671523530236638775907176203492494673830724219327211969641946675013336465043540261490349000597029300717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0b7729d008479134
  have hBridge7 : q11EdgeS004G007082P04AtanP6 = N3.frac (332209196898776803925333679340638853197794831167243971554196917414365815836217064081073440267353839211190434378920138078522161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6abc8cccb12939ee
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-28848128083 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28848128082 rfl
  have hBridge11 : q11EdgeS004G007082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-28848128083 : Int) * (8729782089909553674671523530236638775907176203492494673830724219327211969641946675013336465043540261490349000597029300717 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-251837871866390226292287423753014878706774553637201158279864040539801594987521585330240706076750501635240900437594144736387939735511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanH0) = N3.frac (-251837871866390226292287423753014878706774553637201158279864040539801594987521585330240706076750501635240900437594144736387939735511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G007082P04AtanDown) = N3.frac (28848128083) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-28848128083) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (28848128083 : Int) * (332209196898776803925333679340638853197794831167243971554196917414365815836217064081073440267353839211190434378920138078522161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (9583613462486479625667403150132400624096219422668014485505081249773398239459979614801025300962073317046209337867494698517252811881947363 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G007082P04AtanDown) * q11EdgeS004G007082P04AtanP6) = N3.frac (9583613462486479625667403150132400624096219422668014485505081249773398239459979614801025300962073317046209337867494698517252811881947363) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (9583613462486479625667403150132400624096219422668014485505081249773398239459979614801025300962073317046209337867494698517252811881947363 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (9583613462486479625667403150132400624096219422668014485505081249773398239459979614801025300962073317046209337867494698517252811881947363 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G007082P04AtanDown) * q11EdgeS004G007082P04AtanP6) / (13 : Rat)) = N3.frac (9583613462486479625667403150132400624096219422668014485505081249773398239459979614801025300962073317046209337867494698517252811881947363) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-251837871866390226292287423753014878706774553637201158279864040539801594987521585330240706076750501635240900437594144736387939735511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (9583613462486479625667403150132400624096219422668014485505081249773398239459979614801025300962073317046209337867494698517252811881947363 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-989473243382259273483964249223866472697593557210218107751040745421689788518789589988546756858958783369415620916465573015666394397352199466263024088826814587 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanH0) - (((-q11EdgeS004G007082P04AtanDown) * q11EdgeS004G007082P04AtanP6) / (13 : Rat))) = N3.frac (-989473243382259273483964249223866472697593557210218107751040745421689788518789589988546756858958783369415620916465573015666394397352199466263024088826814587) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-251837871866390226292287423753014878706774553637201158279864040539801594987521585330240706076750501635240900437594144736387939735511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (9583613462486479625667403150132400624096219422668014485505081249773398239459979614801025300962073317046209337867494698517252811881947363 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-989473243382259207069522954192562666822489726792681782764240146332349403968576529058896957401300052798310285249297485885435682975613938741701037746931588997 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanH0) + (((-q11EdgeS004G007082P04AtanDown) * q11EdgeS004G007082P04AtanP6) / (13 : Rat))) = N3.frac (-989473243382259207069522954192562666822489726792681782764240146332349403968576529058896957401300052798310285249297485885435682975613938741701037746931588997) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-57696256165 : Int) * 549755813888 - (-28848128083 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G007082P04AtanUp - q11EdgeS004G007082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-989473243382259207069522954192562666822489726792681782764240146332349403968576529058896957401300052798310285249297485885435682975613938741701037746931588997 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-989473243365093781843816915366563637621313801958398872200721637361347118171906012704510196859513042494050642202313305695938153516589835462346357472075407237 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanH0) + (((-q11EdgeS004G007082P04AtanDown) * q11EdgeS004G007082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G007082P04AtanUp - q11EdgeS004G007082P04AtanDown)) = N3.frac (-989473243365093781843816915366563637621313801958398872200721637361347118171906012704510196859513042494050642202313305695938153516589835462346357472075407237) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G007082P04AtanSeries.lo = N3.frac (-989473243382259273483964249223866472697593557210218107751040745421689788518789589988546756858958783369415620916465573015666394397352199466263024088826814587) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_918b3e2d11ca4dd4
  have hBridge53 : q11EdgeS004G007082P04AtanSeries.hi = N3.frac (-989473243365093781843816915366563637621313801958398872200721637361347118171906012704510196859513042494050642202313305695938153516589835462346357472075407237) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4b67c127f0881df
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-989473243382259273483964249223866472697593557210218107751040745421689788518789589988546756858958783369415620916465573015666394397352199466263024088826814587 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-989473243382259273483964249223866472697593557210218107751040745421689788518789589988546756858958783369415620916465573015666394397352199466263024088826814587 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanH0) - (((-q11EdgeS004G007082P04AtanDown) * q11EdgeS004G007082P04AtanP6) / (13 : Rat))) = q11EdgeS004G007082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-989473243365093781843816915366563637621313801958398872200721637361347118171906012704510196859513042494050642202313305695938153516589835462346357472075407237 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-989473243365093781843816915366563637621313801958398872200721637361347118171906012704510196859513042494050642202313305695938153516589835462346357472075407237 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G007082P04AtanDown * q11EdgeS004G007082P04AtanH0) + (((-q11EdgeS004G007082P04AtanDown) * q11EdgeS004G007082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G007082P04AtanUp - q11EdgeS004G007082P04AtanDown)) = q11EdgeS004G007082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_43fb3ce3c04a89c6 : q11EdgeS004G007082P04AtanShifted.lo = N3.frac (740167536185545864408408746463068240808715809300754576414643619619698538476621016227892350792048390395679868379730870667674765345958006722301351333210002732308841786537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G007082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03fc70f93ca50d7b : q11EdgeS004G007082P04AtanShifted.hi = N3.frac (148033507237436578652155628505730982413618600624307255569912285136550637786943594864737224972508111711737306189405976236059949584248930231616542603713484378131597906929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G007082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P04AtanShifted_exact : atanS q11EdgeS004G007082P04AtanReduced = q11EdgeS004G007082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G007082P04AtanReduced q11EdgeS004G007082P04AtanRatio q11EdgeS004G007082P04AtanIndex q11EdgeS004G007082P04AtanSeries q11EdgeS004G007082P04AtanShifted
    q11EdgeS004G007082P04AtanIndex_exact q11EdgeS004G007082P04AtanRatio_exact q11EdgeS004G007082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G007082P04AtanSeries.lo = N3.frac (-989473243382259273483964249223866472697593557210218107751040745421689788518789589988546756858958783369415620916465573015666394397352199466263024088826814587) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_918b3e2d11ca4dd4
  have hBridge9 : q11EdgeS004G007082P04AtanSeries.hi = N3.frac (-989473243365093781843816915366563637621313801958398872200721637361347118171906012704510196859513042494050642202313305695938153516589835462346357472075407237) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4b67c127f0881df
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-989473243382259273483964249223866472697593557210218107751040745421689788518789589988546756858958783369415620916465573015666394397352199466263024088826814587 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (740167536185545864408408746463068240808715809300754576414643619619698538476621016227892350792048390395679868379730870667674765345958006722301351333210002732308841786537589 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G007082P04AtanSeries.lo) = N3.frac (740167536185545864408408746463068240808715809300754576414643619619698538476621016227892350792048390395679868379730870667674765345958006722301351333210002732308841786537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-989473243365093781843816915366563637621313801958398872200721637361347118171906012704510196859513042494050642202313305695938153516589835462346357472075407237 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (148033507237436578652155628505730982413618600624307255569912285136550637786943594864737224972508111711737306189405976236059949584248930231616542603713484378131597906929743 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G007082P04AtanSeries.hi) = N3.frac (148033507237436578652155628505730982413618600624307255569912285136550637786943594864737224972508111711737306189405976236059949584248930231616542603713484378131597906929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G007082P04AtanShifted.lo = N3.frac (740167536185545864408408746463068240808715809300754576414643619619698538476621016227892350792048390395679868379730870667674765345958006722301351333210002732308841786537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_43fb3ce3c04a89c6
  have hBridge21 : q11EdgeS004G007082P04AtanShifted.hi = N3.frac (148033507237436578652155628505730982413618600624307255569912285136550637786943594864737224972508111711737306189405976236059949584248930231616542603713484378131597906929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_03fc70f93ca50d7b
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (740167536185545864408408746463068240808715809300754576414643619619698538476621016227892350792048390395679868379730870667674765345958006722301351333210002732308841786537589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (740167536185545864408408746463068240808715809300754576414643619619698538476621016227892350792048390395679868379730870667674765345958006722301351333210002732308841786537589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G007082P04AtanSeries.lo) = q11EdgeS004G007082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (148033507237436578652155628505730982413618600624307255569912285136550637786943594864737224972508111711737306189405976236059949584248930231616542603713484378131597906929743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (148033507237436578652155628505730982413618600624307255569912285136550637786943594864737224972508111711737306189405976236059949584248930231616542603713484378131597906929743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G007082P04AtanSeries.hi) = q11EdgeS004G007082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G007082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b41926ab4db9f335 : q11EdgeS004G007082P04AtanPositive.lo = N3.frac (417429700244509147177262550885514097101260130184577670159769900573230054453893847825902568672508669330417889757807234076689787121310935378908451829358169531621451891218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G007082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2dd240039419b3d2 : q11EdgeS004G007082P04AtanPositive.hi = N3.frac (2087148501224182764747681776953892124449683223765496175513283827542730914758955043641071409111444240726028539414734860629891160045032602055336449892274573428400205026789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G007082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P04AtanPositive_exact : atanP q11EdgeS004G007082P04AtanMagnitude = q11EdgeS004G007082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G007082P04AtanMagnitude q11EdgeS004G007082P04AtanReduced q11EdgeS004G007082P04AtanShifted q11EdgeS004G007082P04AtanPositive
    q11EdgeS004G007082P04AtanReduced_exact q11EdgeS004G007082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P04AtanMagnitude = N3.frac (315076452391597650091) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (1 : Int) * 137399777870000000000 < (315076452391597650091 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177676674521597650090 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G007082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G007082P04AtanShifted.lo = N3.frac (740167536185545864408408746463068240808715809300754576414643619619698538476621016227892350792048390395679868379730870667674765345958006722301351333210002732308841786537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_43fb3ce3c04a89c6
  have hBridge24 : q11EdgeS004G007082P04AtanShifted.hi = N3.frac (148033507237436578652155628505730982413618600624307255569912285136550637786943594864737224972508111711737306189405976236059949584248930231616542603713484378131597906929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_03fc70f93ca50d7b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (148033507237436578652155628505730982413618600624307255569912285136550637786943594864737224972508111711737306189405976236059949584248930231616542603713484378131597906929743 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (417429700244509147177262550885514097101260130184577670159769900573230054453893847825902568672508669330417889757807234076689787121310935378908451829358169531621451891218353 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082P04AtanShifted.hi) = N3.frac (417429700244509147177262550885514097101260130184577670159769900573230054453893847825902568672508669330417889757807234076689787121310935378908451829358169531621451891218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (740167536185545864408408746463068240808715809300754576414643619619698538476621016227892350792048390395679868379730870667674765345958006722301351333210002732308841786537589 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2087148501224182764747681776953892124449683223765496175513283827542730914758955043641071409111444240726028539414734860629891160045032602055336449892274573428400205026789771 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082P04AtanShifted.lo) = N3.frac (2087148501224182764747681776953892124449683223765496175513283827542730914758955043641071409111444240726028539414734860629891160045032602055336449892274573428400205026789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G007082P04AtanPositive.lo = N3.frac (417429700244509147177262550885514097101260130184577670159769900573230054453893847825902568672508669330417889757807234076689787121310935378908451829358169531621451891218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b41926ab4db9f335
  have hBridge46 : q11EdgeS004G007082P04AtanPositive.hi = N3.frac (2087148501224182764747681776953892124449683223765496175513283827542730914758955043641071409111444240726028539414734860629891160045032602055336449892274573428400205026789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2dd240039419b3d2
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (417429700244509147177262550885514097101260130184577670159769900573230054453893847825902568672508669330417889757807234076689787121310935378908451829358169531621451891218353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (417429700244509147177262550885514097101260130184577670159769900573230054453893847825902568672508669330417889757807234076689787121310935378908451829358169531621451891218353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082P04AtanShifted.hi) = q11EdgeS004G007082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2087148501224182764747681776953892124449683223765496175513283827542730914758955043641071409111444240726028539414734860629891160045032602055336449892274573428400205026789771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2087148501224182764747681776953892124449683223765496175513283827542730914758955043641071409111444240726028539414734860629891160045032602055336449892274573428400205026789771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082P04AtanShifted.lo) = q11EdgeS004G007082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G007082P04AtanValue_exact : atanI q11EdgeS004G007082P04AtanArgument = q11EdgeS004G007082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G007082P04AtanArgument q11EdgeS004G007082P04AtanMagnitude q11EdgeS004G007082P04AtanPositive q11EdgeS004G007082P04AtanValue
    q11EdgeS004G007082P04AtanMagnitude_exact q11EdgeS004G007082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P04AtanArgument = N3.frac (315076452391597650091) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (0 : Int) * 137399777870000000000 ≤ (315076452391597650091 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315076452391597650091 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G007082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082P04AtanPositive.lo = N3.frac (417429700244509147177262550885514097101260130184577670159769900573230054453893847825902568672508669330417889757807234076689787121310935378908451829358169531621451891218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b41926ab4db9f335
  have hBridge10 : q11EdgeS004G007082P04AtanPositive.hi = N3.frac (2087148501224182764747681776953892124449683223765496175513283827542730914758955043641071409111444240726028539414734860629891160045032602055336449892274573428400205026789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2dd240039419b3d2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1274966275545 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (417429700244509147177262550885514097101260130184577670159769900573230054453893847825902568672508669330417889757807234076689787121310935378908451829358169531621451891218353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 308320362102600571708528631553579840378612636022775434415491904182636688959963946229813547128068197219805788563284690228307405225118299938683135762886073553964986875772928 rfl
  have hInt13 : (417429700244509147177262550885514097101260130184577670159769900573230054453893847825902568672508669330417889757807234076689787121310935378908451829358169531621451891218353 : Int) * 1099511627776 < ((1274966275545 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 51664696326798135651686529319465090802048108518264246840061952447954978176385090207483575207918992132883885964366538772205757179933964539068777140589126446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G007082P04AtanPositive.lo) = N3.frac (1274966275545) 1099511627776 := root129_rdn_cert (1274966275545 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1274966275547 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2087148501224182764747681776953892124449683223765496175513283827542730914758955043641071409111444240726028539414734860629891160045032602055336449892274573428400205026789771 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1541608786446155123479484393773399915676380257970845453994157207106670992866757782292524650098926673474729820355072091228162275488257380796102356509050416577758799956279295 rfl
  have hInt17 : (2087148501224182764747681776953892124449683223765496175513283827542730914758955043641071409111444240726028539414734860629891160045032602055336449892274573428400205026789771 : Int) * 1099511627776 ≤ (1274966275547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 258316505700838413321591410591824740226923464734352952283612076046287342814987399893960961581009273288718552283184053774403536537003941592657208008325583422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G007082P04AtanPositive.hi) = N3.frac (1274966275547) 1099511627776 := root129_rup_cert (1274966275547 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G007082P04AtanValue.lo = N3.frac (1274966275545) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G007082P04AtanValue.hi = N3.frac (1274966275547) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274966275545 : Int) * 1099511627776 = (1274966275545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G007082P04AtanPositive.lo) = q11EdgeS004G007082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1274966275547 : Int) * 1099511627776 = (1274966275547 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G007082P04AtanPositive.hi) = q11EdgeS004G007082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G007082P04 : EV := ⟨⟨((-61912001409 : Rat) / 1099511627776), ((-61912001405 : Rat) / 1099511627776)⟩, ⟨((1001365389829 : Rat) / 2199023255552), ((125170673729 : Rat) / 274877906944)⟩, ⟨((1274966275545 : Rat) / 1099511627776), ((1274966275547 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G007082P04AtU_exact : edge q11EdgeS004G007082P04U q11EdgeS004G007082Y = q11EdgeS004G007082P04 := by
  refine q11Edge082_exact q11EdgeS004G007082P04U q11EdgeS004G007082Y q11EdgeS004G007082P04LogArgument q11EdgeS004G007082P04AtanArgument q11EdgeS004G007082P04LogValue q11EdgeS004G007082P04AtanValue q11EdgeS004G007082P04
    q11EdgeS004G007082P04LogArgument_exact q11EdgeS004G007082P04AtanArgument_exact q11EdgeS004G007082P04LogValue_exact q11EdgeS004G007082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P04U = N3.frac (315076452391597650091) (217999941800047045000) := rfl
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
  have hInt18 : (0 : Int) * 217999941800047045000 ≤ (315076452391597650091 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315076452391597650091 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G007082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43599988360009409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43599988360009408 rfl
  have hInt22 : (0 : Int) * 43599988360009409 ≤ (27479955574000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27479955574000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G007082P04LogValue.lo = N3.frac (1001365389829) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G007082P04LogValue.hi = N3.frac (125170673729) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1001365389829 : Int) * (2199023255552 : Int) = (1001365389829 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P04LogValue.lo) = N3.frac (1001365389829) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (125170673729 : Int) * (274877906944 : Int) = (125170673729 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P04LogValue.hi) = N3.frac (125170673729) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G007082P04AtanValue.lo = N3.frac (1274966275545) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G007082P04AtanValue.hi = N3.frac (1274966275547) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1001365389829 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1197657865723 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1197657865723) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (315076452391597650091 : Int) * (-1197657865723 : Int) * (479386941727285979922657443840000 : Int) = (-377353791510895260626129216730793 : Int) * 217999941800047045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P04LogValue.lo) - (1 : Rat))) = N3.frac (-377353791510895260626129216730793) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27479955574000000 : Int) * (1274966275545 : Int) * (374521048224442171814576128 : Int) = (273718879768162833108046875 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G007082Y * q11EdgeS004G007082P04AtanValue.lo) = N3.frac (273718879768162833108046875) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-377353791510895260626129216730793 : Int) * 374521048224442171814576128 + (273718879768162833108046875 : Int) * 479386941727285979922657443840000) * (479386941727285979922657443840000 : Int) = (-26993625407646834247829216730793 : Int) * 479386941727285979922657443840000 * 374521048224442171814576128 := rfl
  have hBridge57 : ((q11EdgeS004G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P04AtanValue.lo)) = N3.frac (-26993625407646834247829216730793) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((125170673729 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-149707233215 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P04LogValue.hi) - (1 : Rat)) = N3.frac (-149707233215) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11984673543182149498066436096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (315076452391597650091 : Int) * (-149707233215 : Int) * (11984673543182149498066436096000 : Int) = (-9433844787748750781723860594513 : Int) * 217999941800047045000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9433844787748750781723860594513) (11984673543182149498066436096000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27479955574000000 : Int) * (1274966275547 : Int) * (374521048224442171814576128 : Int) = (273718879768592207413890625 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G007082Y * q11EdgeS004G007082P04AtanValue.hi) = N3.frac (273718879768592207413890625) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11984673543182149498066436096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11984673543182149498066436096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9433844787748750781723860594513 : Int) * 374521048224442171814576128 + (273718879768592207413890625 : Int) * 11984673543182149498066436096000) * (11984673543182149498066436096000 : Int) = (-674840635153800144479360594513 : Int) * 11984673543182149498066436096000 * 374521048224442171814576128 := rfl
  have hBridge77 : ((q11EdgeS004G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P04AtanValue.hi)) = N3.frac (-674840635153800144479360594513) (11984673543182149498066436096000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (479386941727285979922657443840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-61912001409 : Int) * 479386941727285979922657443840000 ≤ (-26993625407646834247829216730793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138568201153546691921113757253632 rfl
  have hInt80 : (-26993625407646834247829216730793 : Int) * 1099511627776 < ((-61912001409 : Int)+1) * 479386941727285979922657443840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340818740573739288001543686586367 rfl
  have hBridge81 : (rdn ((q11EdgeS004G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P04AtanValue.lo))) = N3.frac (-61912001409) 1099511627776 := root129_rdn_cert (-61912001409 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11984673543182149498066436096000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-61912001405 : Int)-1) * 11984673543182149498066436096000 < (-674840635153800144479360594513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8599716469705638548301426982911 rfl
  have hInt84 : (-674840635153800144479360594513 : Int) * 1099511627776 ≤ (-61912001405 : Int) * 11984673543182149498066436096000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3384957073476510949765009113088 rfl
  have hBridge85 : (rup ((q11EdgeS004G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P04AtanValue.hi))) = N3.frac (-61912001405) 1099511627776 := root129_rup_cert (-61912001405 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G007082P04.g.lo = N3.frac (-61912001409) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-61912001409 : Int) * 1099511627776 = (-61912001409 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P04AtanValue.lo))) = q11EdgeS004G007082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G007082P04.g.hi = N3.frac (-61912001405) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-61912001405 : Int) * 1099511627776 = (-61912001405 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P04AtanValue.hi))) = q11EdgeS004G007082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G007082P04.l.lo = N3.frac (1001365389829) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1001365389829 : Int) * 2199023255552 = (1001365389829 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P04LogValue.lo) = q11EdgeS004G007082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G007082P04.l.hi = N3.frac (125170673729) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125170673729 : Int) * 274877906944 = (125170673729 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P04LogValue.hi) = q11EdgeS004G007082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G007082P04.a.lo = N3.frac (1274966275545) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1274966275545 : Int) * 1099511627776 = (1274966275545 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G007082P04AtanValue.lo = q11EdgeS004G007082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G007082P04.a.hi = N3.frac (1274966275547) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1274966275547 : Int) * 1099511627776 = (1274966275547 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G007082P04AtanValue.hi = q11EdgeS004G007082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G007082P04_exact : edge (q11EdgeS004G007082X - pinnedEdge 4) q11EdgeS004G007082Y = q11EdgeS004G007082P04 := by
  rw [q11EdgeS004G007082P04U_exact]
  exact q11EdgeS004G007082P04AtU_exact

end Li2Lean.P0.Q11Data
end
