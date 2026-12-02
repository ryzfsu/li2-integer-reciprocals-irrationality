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
def q11EdgeS004G007082P06U : Rat := ((260576466941585888841 : Rat) / 217999941800047045000)
def q11EdgeS004G007082P06LogArgument : Rat := ((86778794082484745322797217876496008323281 : Rat) / 47523974624823898854523964213232025000000)
def q11EdgeS004G007082P06AtanArgument : Rat := ((260576466941585888841 : Rat) / 137399777870000000000)
theorem q11EdgeS004G007082P06U_exact : q11EdgeS004G007082X - pinnedEdge 6 = q11EdgeS004G007082P06U := by
  have hBridge1 : q11EdgeS004G007082X = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478576408741632933841 : Int) * 32 - (32 : Int) * 217999941800047045000) * (217999941800047045000 : Int) = (260576466941585888841 : Int) * 217999941800047045000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G007082X - pinnedEdge 6) = N3.frac (260576466941585888841) (217999941800047045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G007082P06U = N3.frac (260576466941585888841) (217999941800047045000) := rfl
  have hInt9 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260576466941585888841 : Int) * 217999941800047045000 = (260576466941585888841 : Int) * 217999941800047045000 := rfl
  have hBridge12 : (q11EdgeS004G007082X - pinnedEdge 6) = q11EdgeS004G007082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G007082P06LogArgument_exact : q11EdgeS004G007082P06U ^ 2 + q11EdgeS004G007082Y ^ 2 = q11EdgeS004G007082P06LogArgument := by
  have hBridge1 : q11EdgeS004G007082P06U = N3.frac (260576466941585888841) (217999941800047045000) := rfl
  have hInt2 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260576466941585888841 : Int) * (260576466941585888841 : Int) * (47523974624823898854523964213232025000000 : Int) = (67900095123759403585897217876496008323281 : Int) * 217999941800047045000 * 217999941800047045000 := rfl
  have hBridge6 : (q11EdgeS004G007082P06U * q11EdgeS004G007082P06U) = N3.frac (67900095123759403585897217876496008323281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P06U ^ 2) = (q11EdgeS004G007082P06U * q11EdgeS004G007082P06U) := pow_two q11EdgeS004G007082P06U
  have hBridge8 : (q11EdgeS004G007082P06U ^ 2) = N3.frac (67900095123759403585897217876496008323281) (47523974624823898854523964213232025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((67900095123759403585897217876496008323281 : Int) * 1900958984992955954180958568529281 + (755147958349013669476000000000000 : Int) * 47523974624823898854523964213232025000000) * (47523974624823898854523964213232025000000 : Int) = (86778794082484745322797217876496008323281 : Int) * 47523974624823898854523964213232025000000 * 1900958984992955954180958568529281 := rfl
  have hBridge21 : ((q11EdgeS004G007082P06U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = N3.frac (86778794082484745322797217876496008323281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G007082P06LogArgument = N3.frac (86778794082484745322797217876496008323281) (47523974624823898854523964213232025000000) := rfl
  have hInt23 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86778794082484745322797217876496008323281 : Int) * 47523974624823898854523964213232025000000 = (86778794082484745322797217876496008323281 : Int) * 47523974624823898854523964213232025000000 := rfl
  have hBridge26 : ((q11EdgeS004G007082P06U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = q11EdgeS004G007082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G007082P06AtanArgument_exact : q11EdgeS004G007082P06U / q11EdgeS004G007082Y = q11EdgeS004G007082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G007082P06U = N3.frac (260576466941585888841) (217999941800047045000) := rfl
  have hBridge2 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27479955574000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (260576466941585888841 : Int) * 43599988360009409 * (137399777870000000000 : Int) = (260576466941585888841 : Int) * 217999941800047045000 * (27479955574000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G007082P06U / q11EdgeS004G007082Y) = N3.frac (260576466941585888841) (137399777870000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G007082P06AtanArgument = N3.frac (260576466941585888841) (137399777870000000000) := rfl
  have hInt10 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (260576466941585888841 : Int) * 137399777870000000000 = (260576466941585888841 : Int) * 137399777870000000000 := rfl
  have hBridge13 : (q11EdgeS004G007082P06U / q11EdgeS004G007082Y) = q11EdgeS004G007082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G007082P06LogK : Int := 1
def q11EdgeS004G007082P06LogDown : Rat := ((1003854306077 : Rat) / 1099511627776)
def q11EdgeS004G007082P06LogUp : Rat := ((501927153039 : Rat) / 549755813888)
def q11EdgeS004G007082P06LogY : Rat := ((-95657321699 : Rat) / 2103365933853)
theorem q11EdgeS004G007082P06LogK_exact : logRed q11EdgeS004G007082P06LogArgument = q11EdgeS004G007082P06LogK := by
  have hBridge1 : q11EdgeS004G007082P06LogArgument = N3.frac (86778794082484745322797217876496008323281) (47523974624823898854523964213232025000000) := rfl
  have hInt2 : (47523974624823898854523964213232025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (336419817683136023554336555182732843121 : Int) * 86778794082484745322797217876496008323281 + (-614302703308458823057834918543679088369 : Int) * 47523974624823898854523964213232025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G007082P06LogArgument.num = (86778794082484745322797217876496008323281 : Int) ∧ q11EdgeS004G007082P06LogArgument.den = (47523974624823898854523964213232025000000 : Nat) := N3.canonical hInt2 (336419817683136023554336555182732843121) (-614302703308458823057834918543679088369) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 86778794082484745322797217876496008323281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (86778794082484745322797217876496008323281 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 86778794082484745322797217876496008323281 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 47523974624823898854523964213232025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (47523974624823898854523964213232025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 47523974624823898854523964213232025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86778794082484745322797217876496008323281 : Int) * 1 * (47523974624823898854523964213232025000000 : Int) = (86778794082484745322797217876496008323281 : Int) * 47523974624823898854523964213232025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G007082P06LogArgument / pow2z (0 : Int)) = N3.frac (86778794082484745322797217876496008323281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (47523974624823898854523964213232025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47523974624823898854523964213232024999999 rfl
  have hInt41 : (4 : Int) * 47523974624823898854523964213232025000000 < (86778794082484745322797217876496008323281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70240483748158640550295796776559924969842 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G007082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (135 : Int) - 135 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G007082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G007082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 86778794082484745322797217876496008323281 : Int) - (Nat.log2 47523974624823898854523964213232025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G007082P06LogArgument (0) he hBridge42
theorem q11EdgeS004G007082P06LogDown_exact : rdn (q11EdgeS004G007082P06LogArgument / pow2z q11EdgeS004G007082P06LogK) = q11EdgeS004G007082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G007082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G007082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P06LogArgument = N3.frac (86778794082484745322797217876496008323281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95047949249647797709047928426464050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86778794082484745322797217876496008323281 : Int) * 1 * (95047949249647797709047928426464050000000 : Int) = (86778794082484745322797217876496008323281 : Int) * 47523974624823898854523964213232025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P06LogArgument / pow2z q11EdgeS004G007082P06LogK) = N3.frac (86778794082484745322797217876496008323281) (95047949249647797709047928426464050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (95047949249647797709047928426464050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1003854306077 : Int) * 95047949249647797709047928426464050000000 ≤ (86778794082484745322797217876496008323281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24015934689993054067820807160104897053056 rfl
  have hInt18 : (86778794082484745322797217876496008323281 : Int) * 1099511627776 < ((1003854306077 : Int)+1) * 95047949249647797709047928426464050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71032014559654743641227121266359152946943 rfl
  have hBridge19 : (rdn (q11EdgeS004G007082P06LogArgument / pow2z q11EdgeS004G007082P06LogK)) = N3.frac (1003854306077) 1099511627776 := root129_rdn_cert (1003854306077 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082P06LogDown = N3.frac (1003854306077) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1003854306077 : Int) * 1099511627776 = (1003854306077 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G007082P06LogArgument / pow2z q11EdgeS004G007082P06LogK)) = q11EdgeS004G007082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082P06LogUp_exact : rup (q11EdgeS004G007082P06LogArgument / pow2z q11EdgeS004G007082P06LogK) = q11EdgeS004G007082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G007082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G007082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P06LogArgument = N3.frac (86778794082484745322797217876496008323281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95047949249647797709047928426464050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86778794082484745322797217876496008323281 : Int) * 1 * (95047949249647797709047928426464050000000 : Int) = (86778794082484745322797217876496008323281 : Int) * 47523974624823898854523964213232025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P06LogArgument / pow2z q11EdgeS004G007082P06LogK) = N3.frac (86778794082484745322797217876496008323281) (95047949249647797709047928426464050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (95047949249647797709047928426464050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1003854306078 : Int)-1) * 95047949249647797709047928426464050000000 < (86778794082484745322797217876496008323281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24015934689993054067820807160104897053055 rfl
  have hInt18 : (86778794082484745322797217876496008323281 : Int) * 1099511627776 ≤ (1003854306078 : Int) * 95047949249647797709047928426464050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71032014559654743641227121266359152946944 rfl
  have hBridge19 : (rup (q11EdgeS004G007082P06LogArgument / pow2z q11EdgeS004G007082P06LogK)) = N3.frac (1003854306078) 1099511627776 := root129_rup_cert (1003854306078 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082P06LogUp = N3.frac (501927153039) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1003854306078 : Int) * 549755813888 = (501927153039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G007082P06LogArgument / pow2z q11EdgeS004G007082P06LogK)) = q11EdgeS004G007082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082P06LogY_exact : logCoordinate q11EdgeS004G007082P06LogDown = q11EdgeS004G007082P06LogY := by
  have hBridge1 : q11EdgeS004G007082P06LogDown = N3.frac (1003854306077) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1003854306077 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-95657321699 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G007082P06LogDown - (1 : Rat)) = N3.frac (-95657321699) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1003854306077 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2103365933853 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G007082P06LogDown + (1 : Rat)) = N3.frac (2103365933853) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-95657321699 : Int) * 1099511627776 * (2103365933853 : Int) = (-95657321699 : Int) * 1099511627776 * (2103365933853 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G007082P06LogDown - (1 : Rat)) / (q11EdgeS004G007082P06LogDown + (1 : Rat))) = N3.frac (-95657321699) (2103365933853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G007082P06LogDown = ((q11EdgeS004G007082P06LogDown - (1 : Rat)) / (q11EdgeS004G007082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G007082P06LogDown = N3.frac (-95657321699) (2103365933853) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G007082P06LogY = N3.frac (-95657321699) (2103365933853) := rfl
  have hInt23 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-95657321699 : Int) * 2103365933853 = (-95657321699 : Int) * 2103365933853 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G007082P06LogDown = q11EdgeS004G007082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G007082P06LogH0 : Rat := ((217664455073698323794991471997136355174762295138343916512357962751009223777504632142625732418711431254386474401886830907336356 : Rat) / 217514309426923928191893359067306944314221250094954574453523097240442244608946097536954463267010812342377380737496321745937955)
def q11EdgeS004G007082P06LogH1 : Rat := ((16408780715262252203971080092910563477669982124787258082441062676512758323068840684765991649959271801 : Rat) / 49165239737088894226651707361011023761472997583182924259408890188912893418276031615745916569212073995)
def q11EdgeS004G007082P06LogH2 : Rat := ((2225874336101705126088088910898730582744635358630369670936978839028711669536 : Rat) / 11112927718521038014995895224593821953303265447655313156791738039911649829555)
def q11EdgeS004G007082P06LogH3 : Rat := ((71883633562343346738466671592392319440855234555725 : Rat) / 502375918992663292210294953620177804808859672869279)
def q11EdgeS004G007082P06LogH4 : Rat := ((1805480876939924602663004 : Rat) / 16221876922875443495227233)
def q11EdgeS004G007082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082P06LogP1 : Rat := ((9150323194625976246601 : Rat) / 4424148251693302771425609)
def q11EdgeS004G007082P06LogP2 : Rat := ((83728414566110131572724234188496675964053201 : Rat) / 19573087752960907488712790400786148239306221020881)
def q11EdgeS004G007082P06LogP3 : Rat := ((766142053853536981972236373999581083251525585710986949960659419801 : Rat) / 86594241962501594922045936815016794441324146345366076546429127583727141529)
def q11EdgeS004G007082P06LogP4 : Rat := ((7010447405754403252311732645221951260146303335655830559806821005443339752611924358346401 : Rat) / 383105764185108266701182135280605379959529851297529279943445897575944624038514532070747401838016161)
def q11EdgeS004G007082P06LogP5 : Rat := ((64147859501580018701304940378612079471305285452010858652913401472083698455772380345464668852718199404956833001 : Rat) / 1694916696833173466430337862862132033617308442298347333404076082393056451498281279508736077405279057213330239512958351267049)
def q11EdgeS004G007082P06LogP6 : Rat := ((586973646682915961087791708748903505433797688291572940941071740170887083556142776701557786561614067082775438917712875150393950879601 : Rat) / 7498562741060272073537364358742878135321572145671402024573123919977836715281093218579028732159730197400468026589318589047894452531206123617196457841)
theorem q11EdgeS004G007082P06LogH6_exact : hsum (q11EdgeS004G007082P06LogY ^ 2) 6 0 = q11EdgeS004G007082P06LogH6 := by
  have hBridge1 : q11EdgeS004G007082P06LogY = N3.frac (-95657321699) (2103365933853) := rfl
  have hInt2 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95657321699 : Int) * (-95657321699 : Int) * (4424148251693302771425609 : Int) = (9150323194625976246601 : Int) * 2103365933853 * 2103365933853 := rfl
  have hBridge6 : (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) = N3.frac (9150323194625976246601) (4424148251693302771425609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P06LogY ^ 2) = (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) := pow_two q11EdgeS004G007082P06LogY
  have hBridge8 : (q11EdgeS004G007082P06LogY ^ 2) = N3.frac (9150323194625976246601) (4424148251693302771425609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G007082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G007082P06LogH5_exact : hsum (q11EdgeS004G007082P06LogY ^ 2) 5 1 = q11EdgeS004G007082P06LogH5 := by
  have hBridge1 : q11EdgeS004G007082P06LogY = N3.frac (-95657321699) (2103365933853) := rfl
  have hInt2 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95657321699 : Int) * (-95657321699 : Int) * (4424148251693302771425609 : Int) = (9150323194625976246601 : Int) * 2103365933853 * 2103365933853 := rfl
  have hBridge6 : (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) = N3.frac (9150323194625976246601) (4424148251693302771425609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P06LogY ^ 2) = (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) := pow_two q11EdgeS004G007082P06LogY
  have hBridge8 : (q11EdgeS004G007082P06LogY ^ 2) = N3.frac (9150323194625976246601) (4424148251693302771425609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9150323194625976246601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4424148251693302771425609 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G007082P06LogY ^ 2) * q11EdgeS004G007082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082P06LogY ^ 2) * q11EdgeS004G007082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082P06LogY ^ 2) * q11EdgeS004G007082P06LogH6)) = q11EdgeS004G007082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P06LogY ^ 2) 5 0 q11EdgeS004G007082P06LogH6 q11EdgeS004G007082P06LogH5 q11EdgeS004G007082P06LogH6_exact hBridge32
theorem q11EdgeS004G007082P06LogH4_exact : hsum (q11EdgeS004G007082P06LogY ^ 2) 4 2 = q11EdgeS004G007082P06LogH4 := by
  have hBridge1 : q11EdgeS004G007082P06LogY = N3.frac (-95657321699) (2103365933853) := rfl
  have hInt2 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95657321699 : Int) * (-95657321699 : Int) * (4424148251693302771425609 : Int) = (9150323194625976246601 : Int) * 2103365933853 * 2103365933853 := rfl
  have hBridge6 : (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) = N3.frac (9150323194625976246601) (4424148251693302771425609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P06LogY ^ 2) = (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) := pow_two q11EdgeS004G007082P06LogY
  have hBridge8 : (q11EdgeS004G007082P06LogY ^ 2) = N3.frac (9150323194625976246601) (4424148251693302771425609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P06LogH4 = N3.frac (1805480876939924602663004) (16221876922875443495227233) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48665630768626330485681699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9150323194625976246601 : Int) * (1 : Int) * (48665630768626330485681699 : Int) = (9150323194625976246601 : Int) * 4424148251693302771425609 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G007082P06LogY ^ 2) * q11EdgeS004G007082P06LogH5) = N3.frac (9150323194625976246601) (48665630768626330485681699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48665630768626330485681699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16221876922875443495227233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48665630768626330485681699 + (9150323194625976246601 : Int) * 9) * (16221876922875443495227233 : Int) = (1805480876939924602663004 : Int) * 9 * 48665630768626330485681699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082P06LogY ^ 2) * q11EdgeS004G007082P06LogH5)) = N3.frac (1805480876939924602663004) (16221876922875443495227233) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16221876922875443495227233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16221876922875443495227233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1805480876939924602663004 : Int) * 16221876922875443495227233 = (1805480876939924602663004 : Int) * 16221876922875443495227233 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082P06LogY ^ 2) * q11EdgeS004G007082P06LogH5)) = q11EdgeS004G007082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P06LogY ^ 2) 4 1 q11EdgeS004G007082P06LogH5 q11EdgeS004G007082P06LogH4 q11EdgeS004G007082P06LogH5_exact hBridge32
theorem q11EdgeS004G007082P06LogH3_exact : hsum (q11EdgeS004G007082P06LogY ^ 2) 3 3 = q11EdgeS004G007082P06LogH3 := by
  have hBridge1 : q11EdgeS004G007082P06LogY = N3.frac (-95657321699) (2103365933853) := rfl
  have hInt2 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95657321699 : Int) * (-95657321699 : Int) * (4424148251693302771425609 : Int) = (9150323194625976246601 : Int) * 2103365933853 * 2103365933853 := rfl
  have hBridge6 : (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) = N3.frac (9150323194625976246601) (4424148251693302771425609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P06LogY ^ 2) = (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) := pow_two q11EdgeS004G007082P06LogY
  have hBridge8 : (q11EdgeS004G007082P06LogY ^ 2) = N3.frac (9150323194625976246601) (4424148251693302771425609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P06LogH3 = N3.frac (71883633562343346738466671592392319440855234555725) (502375918992663292210294953620177804808859672869279) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P06LogH4 = N3.frac (1805480876939924602663004) (16221876922875443495227233) := rfl
  have hInt19 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16221876922875443495227233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71767988427523327458613564802882543544122810409897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9150323194625976246601 : Int) * (1805480876939924602663004 : Int) * (71767988427523327458613564802882543544122810409897 : Int) = (16520733545717039979015255644253699533203449404 : Int) * 4424148251693302771425609 * 16221876922875443495227233 := rfl
  have hBridge23 : ((q11EdgeS004G007082P06LogY ^ 2) * q11EdgeS004G007082P06LogH4) = N3.frac (16520733545717039979015255644253699533203449404) (71767988427523327458613564802882543544122810409897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71767988427523327458613564802882543544122810409897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502375918992663292210294953620177804808859672869279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71767988427523327458613564802882543544122810409897 + (16520733545717039979015255644253699533203449404 : Int) * 7) * (502375918992663292210294953620177804808859672869279 : Int) = (71883633562343346738466671592392319440855234555725 : Int) * 7 * 71767988427523327458613564802882543544122810409897 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082P06LogY ^ 2) * q11EdgeS004G007082P06LogH4)) = N3.frac (71883633562343346738466671592392319440855234555725) (502375918992663292210294953620177804808859672869279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502375918992663292210294953620177804808859672869279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502375918992663292210294953620177804808859672869279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71883633562343346738466671592392319440855234555725 : Int) * 502375918992663292210294953620177804808859672869279 = (71883633562343346738466671592392319440855234555725 : Int) * 502375918992663292210294953620177804808859672869279 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082P06LogY ^ 2) * q11EdgeS004G007082P06LogH4)) = q11EdgeS004G007082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P06LogY ^ 2) 3 2 q11EdgeS004G007082P06LogH4 q11EdgeS004G007082P06LogH3 q11EdgeS004G007082P06LogH4_exact hBridge32
theorem q11EdgeS004G007082P06LogH2_exact : hsum (q11EdgeS004G007082P06LogY ^ 2) 2 4 = q11EdgeS004G007082P06LogH2 := by
  have hBridge1 : q11EdgeS004G007082P06LogY = N3.frac (-95657321699) (2103365933853) := rfl
  have hInt2 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95657321699 : Int) * (-95657321699 : Int) * (4424148251693302771425609 : Int) = (9150323194625976246601 : Int) * 2103365933853 * 2103365933853 := rfl
  have hBridge6 : (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) = N3.frac (9150323194625976246601) (4424148251693302771425609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P06LogY ^ 2) = (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) := pow_two q11EdgeS004G007082P06LogY
  have hBridge8 : (q11EdgeS004G007082P06LogY ^ 2) = N3.frac (9150323194625976246601) (4424148251693302771425609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P06LogH2 = N3.frac (2225874336101705126088088910898730582744635358630369670936978839028711669536) (11112927718521038014995895224593821953303265447655313156791738039911649829555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P06LogH3 = N3.frac (71883633562343346738466671592392319440855234555725) (502375918992663292210294953620177804808859672869279) := rfl
  have hInt19 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502375918992663292210294953620177804808859672869279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2222585543704207602999179044918764390660653089531062631358347607982329965911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9150323194625976246601 : Int) * (71883633562343346738466671592392319440855234555725 : Int) * (2222585543704207602999179044918764390660653089531062631358347607982329965911 : Int) = (657758479499504617781973195993238416796453819861407915726246209276340725 : Int) * 4424148251693302771425609 * 502375918992663292210294953620177804808859672869279 := rfl
  have hBridge23 : ((q11EdgeS004G007082P06LogY ^ 2) * q11EdgeS004G007082P06LogH3) = N3.frac (657758479499504617781973195993238416796453819861407915726246209276340725) (2222585543704207602999179044918764390660653089531062631358347607982329965911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2222585543704207602999179044918764390660653089531062631358347607982329965911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11112927718521038014995895224593821953303265447655313156791738039911649829555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2222585543704207602999179044918764390660653089531062631358347607982329965911 + (657758479499504617781973195993238416796453819861407915726246209276340725 : Int) * 5) * (11112927718521038014995895224593821953303265447655313156791738039911649829555 : Int) = (2225874336101705126088088910898730582744635358630369670936978839028711669536 : Int) * 5 * 2222585543704207602999179044918764390660653089531062631358347607982329965911 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082P06LogY ^ 2) * q11EdgeS004G007082P06LogH3)) = N3.frac (2225874336101705126088088910898730582744635358630369670936978839028711669536) (11112927718521038014995895224593821953303265447655313156791738039911649829555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11112927718521038014995895224593821953303265447655313156791738039911649829555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11112927718521038014995895224593821953303265447655313156791738039911649829555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2225874336101705126088088910898730582744635358630369670936978839028711669536 : Int) * 11112927718521038014995895224593821953303265447655313156791738039911649829555 = (2225874336101705126088088910898730582744635358630369670936978839028711669536 : Int) * 11112927718521038014995895224593821953303265447655313156791738039911649829555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082P06LogY ^ 2) * q11EdgeS004G007082P06LogH3)) = q11EdgeS004G007082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P06LogY ^ 2) 2 3 q11EdgeS004G007082P06LogH3 q11EdgeS004G007082P06LogH2 q11EdgeS004G007082P06LogH3_exact hBridge32
theorem q11EdgeS004G007082P06LogH1_exact : hsum (q11EdgeS004G007082P06LogY ^ 2) 1 5 = q11EdgeS004G007082P06LogH1 := by
  have hBridge1 : q11EdgeS004G007082P06LogY = N3.frac (-95657321699) (2103365933853) := rfl
  have hInt2 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95657321699 : Int) * (-95657321699 : Int) * (4424148251693302771425609 : Int) = (9150323194625976246601 : Int) * 2103365933853 * 2103365933853 := rfl
  have hBridge6 : (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) = N3.frac (9150323194625976246601) (4424148251693302771425609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P06LogY ^ 2) = (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) := pow_two q11EdgeS004G007082P06LogY
  have hBridge8 : (q11EdgeS004G007082P06LogY ^ 2) = N3.frac (9150323194625976246601) (4424148251693302771425609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P06LogH1 = N3.frac (16408780715262252203971080092910563477669982124787258082441062676512758323068840684765991649959271801) (49165239737088894226651707361011023761472997583182924259408890188912893418276031615745916569212073995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P06LogH2 = N3.frac (2225874336101705126088088910898730582744635358630369670936978839028711669536) (11112927718521038014995895224593821953303265447655313156791738039911649829555) := rfl
  have hInt19 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11112927718521038014995895224593821953303265447655313156791738039911649829555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49165239737088894226651707361011023761472997583182924259408890188912893418276031615745916569212073995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9150323194625976246601 : Int) * (2225874336101705126088088910898730582744635358630369670936978839028711669536 : Int) * (49165239737088894226651707361011023761472997583182924259408890188912893418276031615745916569212073995 : Int) = (20367469565954128420510972573555557178982930392949995971432613541793850310163479517352793555247136 : Int) * 4424148251693302771425609 * 11112927718521038014995895224593821953303265447655313156791738039911649829555 := rfl
  have hBridge23 : ((q11EdgeS004G007082P06LogY ^ 2) * q11EdgeS004G007082P06LogH2) = N3.frac (20367469565954128420510972573555557178982930392949995971432613541793850310163479517352793555247136) (49165239737088894226651707361011023761472997583182924259408890188912893418276031615745916569212073995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49165239737088894226651707361011023761472997583182924259408890188912893418276031615745916569212073995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49165239737088894226651707361011023761472997583182924259408890188912893418276031615745916569212073995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49165239737088894226651707361011023761472997583182924259408890188912893418276031615745916569212073995 + (20367469565954128420510972573555557178982930392949995971432613541793850310163479517352793555247136 : Int) * 3) * (49165239737088894226651707361011023761472997583182924259408890188912893418276031615745916569212073995 : Int) = (16408780715262252203971080092910563477669982124787258082441062676512758323068840684765991649959271801 : Int) * 3 * 49165239737088894226651707361011023761472997583182924259408890188912893418276031615745916569212073995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082P06LogY ^ 2) * q11EdgeS004G007082P06LogH2)) = N3.frac (16408780715262252203971080092910563477669982124787258082441062676512758323068840684765991649959271801) (49165239737088894226651707361011023761472997583182924259408890188912893418276031615745916569212073995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49165239737088894226651707361011023761472997583182924259408890188912893418276031615745916569212073995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49165239737088894226651707361011023761472997583182924259408890188912893418276031615745916569212073995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16408780715262252203971080092910563477669982124787258082441062676512758323068840684765991649959271801 : Int) * 49165239737088894226651707361011023761472997583182924259408890188912893418276031615745916569212073995 = (16408780715262252203971080092910563477669982124787258082441062676512758323068840684765991649959271801 : Int) * 49165239737088894226651707361011023761472997583182924259408890188912893418276031615745916569212073995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082P06LogY ^ 2) * q11EdgeS004G007082P06LogH2)) = q11EdgeS004G007082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P06LogY ^ 2) 1 4 q11EdgeS004G007082P06LogH2 q11EdgeS004G007082P06LogH1 q11EdgeS004G007082P06LogH2_exact hBridge32
theorem q11EdgeS004G007082P06LogH0_exact : hsum (q11EdgeS004G007082P06LogY ^ 2) 0 6 = q11EdgeS004G007082P06LogH0 := by
  have hBridge1 : q11EdgeS004G007082P06LogY = N3.frac (-95657321699) (2103365933853) := rfl
  have hInt2 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95657321699 : Int) * (-95657321699 : Int) * (4424148251693302771425609 : Int) = (9150323194625976246601 : Int) * 2103365933853 * 2103365933853 := rfl
  have hBridge6 : (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) = N3.frac (9150323194625976246601) (4424148251693302771425609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P06LogY ^ 2) = (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) := pow_two q11EdgeS004G007082P06LogY
  have hBridge8 : (q11EdgeS004G007082P06LogY ^ 2) = N3.frac (9150323194625976246601) (4424148251693302771425609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P06LogH0 = N3.frac (217664455073698323794991471997136355174762295138343916512357962751009223777504632142625732418711431254386474401886830907336356) (217514309426923928191893359067306944314221250094954574453523097240442244608946097536954463267010812342377380737496321745937955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P06LogH1 = N3.frac (16408780715262252203971080092910563477669982124787258082441062676512758323068840684765991649959271801) (49165239737088894226651707361011023761472997583182924259408890188912893418276031615745916569212073995) := rfl
  have hInt19 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49165239737088894226651707361011023761472997583182924259408890188912893418276031615745916569212073995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (217514309426923928191893359067306944314221250094954574453523097240442244608946097536954463267010812342377380737496321745937955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9150323194625976246601 : Int) * (16408780715262252203971080092910563477669982124787258082441062676512758323068840684765991649959271801 : Int) * (217514309426923928191893359067306944314221250094954574453523097240442244608946097536954463267010812342377380737496321745937955 : Int) = (150145646774395603098112929829410860541045043389342058834865510566979168558534605671269151700618912009093664390509161398401 : Int) * 4424148251693302771425609 * 49165239737088894226651707361011023761472997583182924259408890188912893418276031615745916569212073995 := rfl
  have hBridge23 : ((q11EdgeS004G007082P06LogY ^ 2) * q11EdgeS004G007082P06LogH1) = N3.frac (150145646774395603098112929829410860541045043389342058834865510566979168558534605671269151700618912009093664390509161398401) (217514309426923928191893359067306944314221250094954574453523097240442244608946097536954463267010812342377380737496321745937955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (217514309426923928191893359067306944314221250094954574453523097240442244608946097536954463267010812342377380737496321745937955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (217514309426923928191893359067306944314221250094954574453523097240442244608946097536954463267010812342377380737496321745937955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 217514309426923928191893359067306944314221250094954574453523097240442244608946097536954463267010812342377380737496321745937955 + (150145646774395603098112929829410860541045043389342058834865510566979168558534605671269151700618912009093664390509161398401 : Int) * 1) * (217514309426923928191893359067306944314221250094954574453523097240442244608946097536954463267010812342377380737496321745937955 : Int) = (217664455073698323794991471997136355174762295138343916512357962751009223777504632142625732418711431254386474401886830907336356 : Int) * 1 * 217514309426923928191893359067306944314221250094954574453523097240442244608946097536954463267010812342377380737496321745937955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082P06LogY ^ 2) * q11EdgeS004G007082P06LogH1)) = N3.frac (217664455073698323794991471997136355174762295138343916512357962751009223777504632142625732418711431254386474401886830907336356) (217514309426923928191893359067306944314221250094954574453523097240442244608946097536954463267010812342377380737496321745937955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (217514309426923928191893359067306944314221250094954574453523097240442244608946097536954463267010812342377380737496321745937955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (217514309426923928191893359067306944314221250094954574453523097240442244608946097536954463267010812342377380737496321745937955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (217664455073698323794991471997136355174762295138343916512357962751009223777504632142625732418711431254386474401886830907336356 : Int) * 217514309426923928191893359067306944314221250094954574453523097240442244608946097536954463267010812342377380737496321745937955 = (217664455073698323794991471997136355174762295138343916512357962751009223777504632142625732418711431254386474401886830907336356 : Int) * 217514309426923928191893359067306944314221250094954574453523097240442244608946097536954463267010812342377380737496321745937955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082P06LogY ^ 2) * q11EdgeS004G007082P06LogH1)) = q11EdgeS004G007082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P06LogY ^ 2) 0 5 q11EdgeS004G007082P06LogH1 q11EdgeS004G007082P06LogH0 q11EdgeS004G007082P06LogH1_exact hBridge32
theorem q11EdgeS004G007082P06LogP0_exact : (q11EdgeS004G007082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G007082P06LogP0 := by
  have hBridge1 : q11EdgeS004G007082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G007082P06LogP1_exact : (q11EdgeS004G007082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G007082P06LogP1 := by
  have hBridge1 : q11EdgeS004G007082P06LogP1 = N3.frac (9150323194625976246601) (4424148251693302771425609) := rfl
  have hBridge2 : q11EdgeS004G007082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082P06LogY = N3.frac (-95657321699) (2103365933853) := rfl
  have hInt4 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95657321699 : Int) * (-95657321699 : Int) * (4424148251693302771425609 : Int) = (9150323194625976246601 : Int) * 2103365933853 * 2103365933853 := rfl
  have hBridge8 : (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) = N3.frac (9150323194625976246601) (4424148251693302771425609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P06LogY ^ 2) = (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) := pow_two q11EdgeS004G007082P06LogY
  have hBridge10 : (q11EdgeS004G007082P06LogY ^ 2) = N3.frac (9150323194625976246601) (4424148251693302771425609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9150323194625976246601 : Int) * (4424148251693302771425609 : Int) = (9150323194625976246601 : Int) * 1 * 4424148251693302771425609 := rfl
  have hBridge15 : (q11EdgeS004G007082P06LogP0 * (q11EdgeS004G007082P06LogY ^ 2)) = N3.frac (9150323194625976246601) (4424148251693302771425609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9150323194625976246601 : Int) * 4424148251693302771425609 = (9150323194625976246601 : Int) * 4424148251693302771425609 := rfl
  have hBridge19 : (q11EdgeS004G007082P06LogP0 * (q11EdgeS004G007082P06LogY ^ 2)) = q11EdgeS004G007082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P06LogY ^ 2) 0 q11EdgeS004G007082P06LogP0 q11EdgeS004G007082P06LogP1 q11EdgeS004G007082P06LogP0_exact hBridge19
theorem q11EdgeS004G007082P06LogP2_exact : (q11EdgeS004G007082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G007082P06LogP2 := by
  have hBridge1 : q11EdgeS004G007082P06LogP2 = N3.frac (83728414566110131572724234188496675964053201) (19573087752960907488712790400786148239306221020881) := rfl
  have hBridge2 : q11EdgeS004G007082P06LogP1 = N3.frac (9150323194625976246601) (4424148251693302771425609) := rfl
  have hBridge3 : q11EdgeS004G007082P06LogY = N3.frac (-95657321699) (2103365933853) := rfl
  have hInt4 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95657321699 : Int) * (-95657321699 : Int) * (4424148251693302771425609 : Int) = (9150323194625976246601 : Int) * 2103365933853 * 2103365933853 := rfl
  have hBridge8 : (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) = N3.frac (9150323194625976246601) (4424148251693302771425609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P06LogY ^ 2) = (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) := pow_two q11EdgeS004G007082P06LogY
  have hBridge10 : (q11EdgeS004G007082P06LogY ^ 2) = N3.frac (9150323194625976246601) (4424148251693302771425609) := hBridge9.trans hBridge8
  have hInt11 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19573087752960907488712790400786148239306221020881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9150323194625976246601 : Int) * (9150323194625976246601 : Int) * (19573087752960907488712790400786148239306221020881 : Int) = (83728414566110131572724234188496675964053201 : Int) * 4424148251693302771425609 * 4424148251693302771425609 := rfl
  have hBridge15 : (q11EdgeS004G007082P06LogP1 * (q11EdgeS004G007082P06LogY ^ 2)) = N3.frac (83728414566110131572724234188496675964053201) (19573087752960907488712790400786148239306221020881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19573087752960907488712790400786148239306221020881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19573087752960907488712790400786148239306221020881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83728414566110131572724234188496675964053201 : Int) * 19573087752960907488712790400786148239306221020881 = (83728414566110131572724234188496675964053201 : Int) * 19573087752960907488712790400786148239306221020881 := rfl
  have hBridge19 : (q11EdgeS004G007082P06LogP1 * (q11EdgeS004G007082P06LogY ^ 2)) = q11EdgeS004G007082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P06LogY ^ 2) 1 q11EdgeS004G007082P06LogP1 q11EdgeS004G007082P06LogP2 q11EdgeS004G007082P06LogP1_exact hBridge19
theorem q11EdgeS004G007082P06LogP3_exact : (q11EdgeS004G007082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G007082P06LogP3 := by
  have hBridge1 : q11EdgeS004G007082P06LogP3 = N3.frac (766142053853536981972236373999581083251525585710986949960659419801) (86594241962501594922045936815016794441324146345366076546429127583727141529) := rfl
  have hBridge2 : q11EdgeS004G007082P06LogP2 = N3.frac (83728414566110131572724234188496675964053201) (19573087752960907488712790400786148239306221020881) := rfl
  have hBridge3 : q11EdgeS004G007082P06LogY = N3.frac (-95657321699) (2103365933853) := rfl
  have hInt4 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95657321699 : Int) * (-95657321699 : Int) * (4424148251693302771425609 : Int) = (9150323194625976246601 : Int) * 2103365933853 * 2103365933853 := rfl
  have hBridge8 : (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) = N3.frac (9150323194625976246601) (4424148251693302771425609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P06LogY ^ 2) = (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) := pow_two q11EdgeS004G007082P06LogY
  have hBridge10 : (q11EdgeS004G007082P06LogY ^ 2) = N3.frac (9150323194625976246601) (4424148251693302771425609) := hBridge9.trans hBridge8
  have hInt11 : (19573087752960907488712790400786148239306221020881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86594241962501594922045936815016794441324146345366076546429127583727141529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83728414566110131572724234188496675964053201 : Int) * (9150323194625976246601 : Int) * (86594241962501594922045936815016794441324146345366076546429127583727141529 : Int) = (766142053853536981972236373999581083251525585710986949960659419801 : Int) * 19573087752960907488712790400786148239306221020881 * 4424148251693302771425609 := rfl
  have hBridge15 : (q11EdgeS004G007082P06LogP2 * (q11EdgeS004G007082P06LogY ^ 2)) = N3.frac (766142053853536981972236373999581083251525585710986949960659419801) (86594241962501594922045936815016794441324146345366076546429127583727141529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86594241962501594922045936815016794441324146345366076546429127583727141529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86594241962501594922045936815016794441324146345366076546429127583727141529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (766142053853536981972236373999581083251525585710986949960659419801 : Int) * 86594241962501594922045936815016794441324146345366076546429127583727141529 = (766142053853536981972236373999581083251525585710986949960659419801 : Int) * 86594241962501594922045936815016794441324146345366076546429127583727141529 := rfl
  have hBridge19 : (q11EdgeS004G007082P06LogP2 * (q11EdgeS004G007082P06LogY ^ 2)) = q11EdgeS004G007082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P06LogY ^ 2) 2 q11EdgeS004G007082P06LogP2 q11EdgeS004G007082P06LogP3 q11EdgeS004G007082P06LogP2_exact hBridge19
theorem q11EdgeS004G007082P06LogP4_exact : (q11EdgeS004G007082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G007082P06LogP4 := by
  have hBridge1 : q11EdgeS004G007082P06LogP4 = N3.frac (7010447405754403252311732645221951260146303335655830559806821005443339752611924358346401) (383105764185108266701182135280605379959529851297529279943445897575944624038514532070747401838016161) := rfl
  have hBridge2 : q11EdgeS004G007082P06LogP3 = N3.frac (766142053853536981972236373999581083251525585710986949960659419801) (86594241962501594922045936815016794441324146345366076546429127583727141529) := rfl
  have hBridge3 : q11EdgeS004G007082P06LogY = N3.frac (-95657321699) (2103365933853) := rfl
  have hInt4 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95657321699 : Int) * (-95657321699 : Int) * (4424148251693302771425609 : Int) = (9150323194625976246601 : Int) * 2103365933853 * 2103365933853 := rfl
  have hBridge8 : (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) = N3.frac (9150323194625976246601) (4424148251693302771425609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P06LogY ^ 2) = (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) := pow_two q11EdgeS004G007082P06LogY
  have hBridge10 : (q11EdgeS004G007082P06LogY ^ 2) = N3.frac (9150323194625976246601) (4424148251693302771425609) := hBridge9.trans hBridge8
  have hInt11 : (86594241962501594922045936815016794441324146345366076546429127583727141529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (383105764185108266701182135280605379959529851297529279943445897575944624038514532070747401838016161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (766142053853536981972236373999581083251525585710986949960659419801 : Int) * (9150323194625976246601 : Int) * (383105764185108266701182135280605379959529851297529279943445897575944624038514532070747401838016161 : Int) = (7010447405754403252311732645221951260146303335655830559806821005443339752611924358346401 : Int) * 86594241962501594922045936815016794441324146345366076546429127583727141529 * 4424148251693302771425609 := rfl
  have hBridge15 : (q11EdgeS004G007082P06LogP3 * (q11EdgeS004G007082P06LogY ^ 2)) = N3.frac (7010447405754403252311732645221951260146303335655830559806821005443339752611924358346401) (383105764185108266701182135280605379959529851297529279943445897575944624038514532070747401838016161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (383105764185108266701182135280605379959529851297529279943445897575944624038514532070747401838016161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (383105764185108266701182135280605379959529851297529279943445897575944624038514532070747401838016161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7010447405754403252311732645221951260146303335655830559806821005443339752611924358346401 : Int) * 383105764185108266701182135280605379959529851297529279943445897575944624038514532070747401838016161 = (7010447405754403252311732645221951260146303335655830559806821005443339752611924358346401 : Int) * 383105764185108266701182135280605379959529851297529279943445897575944624038514532070747401838016161 := rfl
  have hBridge19 : (q11EdgeS004G007082P06LogP3 * (q11EdgeS004G007082P06LogY ^ 2)) = q11EdgeS004G007082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P06LogY ^ 2) 3 q11EdgeS004G007082P06LogP3 q11EdgeS004G007082P06LogP4 q11EdgeS004G007082P06LogP3_exact hBridge19
theorem q11EdgeS004G007082P06LogP5_exact : (q11EdgeS004G007082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G007082P06LogP5 := by
  have hBridge1 : q11EdgeS004G007082P06LogP5 = N3.frac (64147859501580018701304940378612079471305285452010858652913401472083698455772380345464668852718199404956833001) (1694916696833173466430337862862132033617308442298347333404076082393056451498281279508736077405279057213330239512958351267049) := rfl
  have hBridge2 : q11EdgeS004G007082P06LogP4 = N3.frac (7010447405754403252311732645221951260146303335655830559806821005443339752611924358346401) (383105764185108266701182135280605379959529851297529279943445897575944624038514532070747401838016161) := rfl
  have hBridge3 : q11EdgeS004G007082P06LogY = N3.frac (-95657321699) (2103365933853) := rfl
  have hInt4 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95657321699 : Int) * (-95657321699 : Int) * (4424148251693302771425609 : Int) = (9150323194625976246601 : Int) * 2103365933853 * 2103365933853 := rfl
  have hBridge8 : (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) = N3.frac (9150323194625976246601) (4424148251693302771425609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P06LogY ^ 2) = (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) := pow_two q11EdgeS004G007082P06LogY
  have hBridge10 : (q11EdgeS004G007082P06LogY ^ 2) = N3.frac (9150323194625976246601) (4424148251693302771425609) := hBridge9.trans hBridge8
  have hInt11 : (383105764185108266701182135280605379959529851297529279943445897575944624038514532070747401838016161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1694916696833173466430337862862132033617308442298347333404076082393056451498281279508736077405279057213330239512958351267049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7010447405754403252311732645221951260146303335655830559806821005443339752611924358346401 : Int) * (9150323194625976246601 : Int) * (1694916696833173466430337862862132033617308442298347333404076082393056451498281279508736077405279057213330239512958351267049 : Int) = (64147859501580018701304940378612079471305285452010858652913401472083698455772380345464668852718199404956833001 : Int) * 383105764185108266701182135280605379959529851297529279943445897575944624038514532070747401838016161 * 4424148251693302771425609 := rfl
  have hBridge15 : (q11EdgeS004G007082P06LogP4 * (q11EdgeS004G007082P06LogY ^ 2)) = N3.frac (64147859501580018701304940378612079471305285452010858652913401472083698455772380345464668852718199404956833001) (1694916696833173466430337862862132033617308442298347333404076082393056451498281279508736077405279057213330239512958351267049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1694916696833173466430337862862132033617308442298347333404076082393056451498281279508736077405279057213330239512958351267049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1694916696833173466430337862862132033617308442298347333404076082393056451498281279508736077405279057213330239512958351267049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64147859501580018701304940378612079471305285452010858652913401472083698455772380345464668852718199404956833001 : Int) * 1694916696833173466430337862862132033617308442298347333404076082393056451498281279508736077405279057213330239512958351267049 = (64147859501580018701304940378612079471305285452010858652913401472083698455772380345464668852718199404956833001 : Int) * 1694916696833173466430337862862132033617308442298347333404076082393056451498281279508736077405279057213330239512958351267049 := rfl
  have hBridge19 : (q11EdgeS004G007082P06LogP4 * (q11EdgeS004G007082P06LogY ^ 2)) = q11EdgeS004G007082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P06LogY ^ 2) 4 q11EdgeS004G007082P06LogP4 q11EdgeS004G007082P06LogP5 q11EdgeS004G007082P06LogP4_exact hBridge19
theorem q11EdgeS004G007082P06LogP6_exact : (q11EdgeS004G007082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G007082P06LogP6 := by
  have hBridge1 : q11EdgeS004G007082P06LogP6 = N3.frac (586973646682915961087791708748903505433797688291572940941071740170887083556142776701557786561614067082775438917712875150393950879601) (7498562741060272073537364358742878135321572145671402024573123919977836715281093218579028732159730197400468026589318589047894452531206123617196457841) := rfl
  have hBridge2 : q11EdgeS004G007082P06LogP5 = N3.frac (64147859501580018701304940378612079471305285452010858652913401472083698455772380345464668852718199404956833001) (1694916696833173466430337862862132033617308442298347333404076082393056451498281279508736077405279057213330239512958351267049) := rfl
  have hBridge3 : q11EdgeS004G007082P06LogY = N3.frac (-95657321699) (2103365933853) := rfl
  have hInt4 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95657321699 : Int) * (-95657321699 : Int) * (4424148251693302771425609 : Int) = (9150323194625976246601 : Int) * 2103365933853 * 2103365933853 := rfl
  have hBridge8 : (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) = N3.frac (9150323194625976246601) (4424148251693302771425609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P06LogY ^ 2) = (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) := pow_two q11EdgeS004G007082P06LogY
  have hBridge10 : (q11EdgeS004G007082P06LogY ^ 2) = N3.frac (9150323194625976246601) (4424148251693302771425609) := hBridge9.trans hBridge8
  have hInt11 : (1694916696833173466430337862862132033617308442298347333404076082393056451498281279508736077405279057213330239512958351267049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7498562741060272073537364358742878135321572145671402024573123919977836715281093218579028732159730197400468026589318589047894452531206123617196457841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64147859501580018701304940378612079471305285452010858652913401472083698455772380345464668852718199404956833001 : Int) * (9150323194625976246601 : Int) * (7498562741060272073537364358742878135321572145671402024573123919977836715281093218579028732159730197400468026589318589047894452531206123617196457841 : Int) = (586973646682915961087791708748903505433797688291572940941071740170887083556142776701557786561614067082775438917712875150393950879601 : Int) * 1694916696833173466430337862862132033617308442298347333404076082393056451498281279508736077405279057213330239512958351267049 * 4424148251693302771425609 := rfl
  have hBridge15 : (q11EdgeS004G007082P06LogP5 * (q11EdgeS004G007082P06LogY ^ 2)) = N3.frac (586973646682915961087791708748903505433797688291572940941071740170887083556142776701557786561614067082775438917712875150393950879601) (7498562741060272073537364358742878135321572145671402024573123919977836715281093218579028732159730197400468026589318589047894452531206123617196457841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7498562741060272073537364358742878135321572145671402024573123919977836715281093218579028732159730197400468026589318589047894452531206123617196457841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7498562741060272073537364358742878135321572145671402024573123919977836715281093218579028732159730197400468026589318589047894452531206123617196457841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (586973646682915961087791708748903505433797688291572940941071740170887083556142776701557786561614067082775438917712875150393950879601 : Int) * 7498562741060272073537364358742878135321572145671402024573123919977836715281093218579028732159730197400468026589318589047894452531206123617196457841 = (586973646682915961087791708748903505433797688291572940941071740170887083556142776701557786561614067082775438917712875150393950879601 : Int) * 7498562741060272073537364358742878135321572145671402024573123919977836715281093218579028732159730197400468026589318589047894452531206123617196457841 := rfl
  have hBridge19 : (q11EdgeS004G007082P06LogP5 * (q11EdgeS004G007082P06LogY ^ 2)) = q11EdgeS004G007082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P06LogY ^ 2) 5 q11EdgeS004G007082P06LogP5 q11EdgeS004G007082P06LogP6 q11EdgeS004G007082P06LogP5_exact hBridge19
def q11EdgeS004G007082P06LogPositive : QI := ⟨((2586119945 : Rat) / 4294967296), ((331023352961 : Rat) / 549755813888)⟩
theorem q11EdgeS004G007082P06LogPositive_exact : logPos q11EdgeS004G007082P06LogArgument q11EdgeS004G007082P06LogK = q11EdgeS004G007082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G007082P06LogArgument q11EdgeS004G007082P06LogK q11EdgeS004G007082P06LogDown q11EdgeS004G007082P06LogUp q11EdgeS004G007082P06LogY q11EdgeS004G007082P06LogH0 q11EdgeS004G007082P06LogP6 q11EdgeS004G007082P06LogPositive
    q11EdgeS004G007082P06LogDown_exact q11EdgeS004G007082P06LogUp_exact q11EdgeS004G007082P06LogY_exact q11EdgeS004G007082P06LogH0_exact q11EdgeS004G007082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P06LogDown = N3.frac (1003854306077) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G007082P06LogUp = N3.frac (501927153039) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G007082P06LogY = N3.frac (-95657321699) (2103365933853) := rfl
  have hBridge7 : q11EdgeS004G007082P06LogH0 = N3.frac (217664455073698323794991471997136355174762295138343916512357962751009223777504632142625732418711431254386474401886830907336356) (217514309426923928191893359067306944314221250094954574453523097240442244608946097536954463267010812342377380737496321745937955) := rfl
  have hBridge8 : q11EdgeS004G007082P06LogP6 = N3.frac (586973646682915961087791708748903505433797688291572940941071740170887083556142776701557786561614067082775438917712875150393950879601) (7498562741060272073537364358742878135321572145671402024573123919977836715281093218579028732159730197400468026589318589047894452531206123617196457841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1003854306077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003854306076 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G007082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2103365933853 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2103365933852 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-95657321699 : Int) * 1 < (0 : Int) * 2103365933853 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95657321698 rfl
  have hBridge16 : q11EdgeS004G007082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G007082P06LogY) = N3.frac (95657321699) (2103365933853) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-95657321699) (2103365933853))
  have hInt18 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (217514309426923928191893359067306944314221250094954574453523097240442244608946097536954463267010812342377380737496321745937955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (457512188574152249482532888978795116009273848374431193419048826573047729110607363243956247807152582590372737801068084642297338127972090615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-95657321699 : Int) * (217664455073698323794991471997136355174762295138343916512357962751009223777504632142625732418711431254386474401886830907336356 : Int) * (457512188574152249482532888978795116009273848374431193419048826573047729110607363243956247807152582590372737801068084642297338127972090615 : Int) = (-20821198801422293312934565761791622333720560231904147731922223751917548355801040596329805336532172746549570086735717196694689865090388844 : Int) * 2103365933853 * 217514309426923928191893359067306944314221250094954574453523097240442244608946097536954463267010812342377380737496321745937955 := rfl
  have hBridge22 : (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogH0) = N3.frac (-20821198801422293312934565761791622333720560231904147731922223751917548355801040596329805336532172746549570086735717196694689865090388844) (457512188574152249482532888978795116009273848374431193419048826573047729110607363243956247807152582590372737801068084642297338127972090615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (457512188574152249482532888978795116009273848374431193419048826573047729110607363243956247807152582590372737801068084642297338127972090615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (457512188574152249482532888978795116009273848374431193419048826573047729110607363243956247807152582590372737801068084642297338127972090615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-20821198801422293312934565761791622333720560231904147731922223751917548355801040596329805336532172746549570086735717196694689865090388844 : Int) * (457512188574152249482532888978795116009273848374431193419048826573047729110607363243956247807152582590372737801068084642297338127972090615 : Int) = (-41642397602844586625869131523583244667441120463808295463844447503835096711602081192659610673064345493099140173471434393389379730180777688 : Int) * 1 * 457512188574152249482532888978795116009273848374431193419048826573047729110607363243956247807152582590372737801068084642297338127972090615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogH0)) = N3.frac (-41642397602844586625869131523583244667441120463808295463844447503835096711602081192659610673064345493099140173471434393389379730180777688) (457512188574152249482532888978795116009273848374431193419048826573047729110607363243956247807152582590372737801068084642297338127972090615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7498562741060272073537364358742878135321572145671402024573123919977836715281093218579028732159730197400468026589318589047894452531206123617196457841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15772221422405550597314175073515532374213633900636241471092043647629674565699966713091224218900869520215759463766310128567656853291678547826516585836498709191373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95657321699 : Int) * (586973646682915961087791708748903505433797688291572940941071740170887083556142776701557786561614067082775438917712875150393950879601 : Int) * (15772221422405550597314175073515532374213633900636241471092043647629674565699966713091224218900869520215759463766310128567656853291678547826516585836498709191373 : Int) = (56148326949582856337156657465298775432789580016189518522323627251364286985933842518516035303562695899620816622327584887575457165873596873762099 : Int) * 2103365933853 * 7498562741060272073537364358742878135321572145671402024573123919977836715281093218579028732159730197400468026589318589047894452531206123617196457841 := rfl
  have hBridge32 : ((-q11EdgeS004G007082P06LogY) * q11EdgeS004G007082P06LogP6) = N3.frac (56148326949582856337156657465298775432789580016189518522323627251364286985933842518516035303562695899620816622327584887575457165873596873762099) (15772221422405550597314175073515532374213633900636241471092043647629674565699966713091224218900869520215759463766310128567656853291678547826516585836498709191373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2103365933853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-95657321699 : Int) * (-95657321699 : Int) * (4424148251693302771425609 : Int) = (9150323194625976246601 : Int) * 2103365933853 * 2103365933853 := rfl
  have hBridge37 : (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) = N3.frac (9150323194625976246601) (4424148251693302771425609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G007082P06LogY ^ 2) = (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogY) := pow_two q11EdgeS004G007082P06LogY
  have hBridge39 : (q11EdgeS004G007082P06LogY ^ 2) = N3.frac (9150323194625976246601) (4424148251693302771425609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4424148251693302771425609 - (9150323194625976246601 : Int) * 1) * (4424148251693302771425609 : Int) = (4414997928498676795179008 : Int) * 1 * 4424148251693302771425609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G007082P06LogY ^ 2)) = N3.frac (4414997928498676795179008) (4424148251693302771425609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15772221422405550597314175073515532374213633900636241471092043647629674565699966713091224218900869520215759463766310128567656853291678547826516585836498709191373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4424148251693302771425609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15739600245333336372275953110385762819876903544113043503129349653892599515771055783057435331608532753552846167083159850356006171969470124291350880163245248741376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4414997928498676795179008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (56148326949582856337156657465298775432789580016189518522323627251364286985933842518516035303562695899620816622327584887575457165873596873762099 : Int) * 4424148251693302771425609 * (15739600245333336372275953110385762819876903544113043503129349653892599515771055783057435331608532753552846167083159850356006171969470124291350880163245248741376 : Int) = (56148326949582856337156657465298775432789580016189518522323627251364286985933842518516035303562695899620816622327584887575457165873596873762099 : Int) * 15772221422405550597314175073515532374213633900636241471092043647629674565699966713091224218900869520215759463766310128567656853291678547826516585836498709191373 * (4414997928498676795179008 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G007082P06LogY) * q11EdgeS004G007082P06LogP6) / ((1 : Rat) - (q11EdgeS004G007082P06LogY ^ 2))) = N3.frac (56148326949582856337156657465298775432789580016189518522323627251364286985933842518516035303562695899620816622327584887575457165873596873762099) (15739600245333336372275953110385762819876903544113043503129349653892599515771055783057435331608532753552846167083159850356006171969470124291350880163245248741376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15739600245333336372275953110385762819876903544113043503129349653892599515771055783057435331608532753552846167083159850356006171969470124291350880163245248741376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7869800122666668186137976555192881409938451772056521751564674826946299757885527891528717665804266376776423083541579925178003085984735062145675440081622624370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (56148326949582856337156657465298775432789580016189518522323627251364286985933842518516035303562695899620816622327584887575457165873596873762099 : Int) * (7869800122666668186137976555192881409938451772056521751564674826946299757885527891528717665804266376776423083541579925178003085984735062145675440081622624370688 : Int) = (56148326949582856337156657465298775432789580016189518522323627251364286985933842518516035303562695899620816622327584887575457165873596873762099 : Int) * 1 * 15739600245333336372275953110385762819876903544113043503129349653892599515771055783057435331608532753552846167083159850356006171969470124291350880163245248741376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G007082P06LogY) * q11EdgeS004G007082P06LogP6) / ((1 : Rat) - (q11EdgeS004G007082P06LogY ^ 2)))) = N3.frac (56148326949582856337156657465298775432789580016189518522323627251364286985933842518516035303562695899620816622327584887575457165873596873762099) (7869800122666668186137976555192881409938451772056521751564674826946299757885527891528717665804266376776423083541579925178003085984735062145675440081622624370688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G007082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G007082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G007082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G007082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((501927153039 : Int) * 1099511627776 - (1003854306077 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G007082P06LogUp - q11EdgeS004G007082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1003854306077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1003854306077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1003854306077 : Int) = (1 : Int) * 1099511627776 * (1003854306077 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G007082P06LogUp - q11EdgeS004G007082P06LogDown) / q11EdgeS004G007082P06LogDown) = N3.frac (1) (1003854306077) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (457512188574152249482532888978795116009273848374431193419048826573047729110607363243956247807152582590372737801068084642297338127972090615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7869800122666668186137976555192881409938451772056521751564674826946299757885527891528717665804266376776423083541579925178003085984735062145675440081622624370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (432839006746666750237588710535608477546614847463108696336057115482046486683704034034079471619234650722703269594786895884790169729160428418012149204489244340387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-41642397602844586625869131523583244667441120463808295463844447503835096711602081192659610673064345493099140173471434393389379730180777688 : Int) * 7869800122666668186137976555192881409938451772056521751564674826946299757885527891528717665804266376776423083541579925178003085984735062145675440081622624370688 - (56148326949582856337156657465298775432789580016189518522323627251364286985933842518516035303562695899620816622327584887575457165873596873762099 : Int) * 457512188574152249482532888978795116009273848374431193419048826573047729110607363243956247807152582590372737801068084642297338127972090615) * (432839006746666750237588710535608477546614847463108696336057115482046486683704034034079471619234650722703269594786895884790169729160428418012149204489244340387840 : Int) = (-39396664104487956139454825911533768837031975613992504173630151393004613052703692779643618816540233151789650494039678681500603846047374278805499452790588902424053 : Int) * 457512188574152249482532888978795116009273848374431193419048826573047729110607363243956247807152582590372737801068084642297338127972090615 * 7869800122666668186137976555192881409938451772056521751564674826946299757885527891528717665804266376776423083541579925178003085984735062145675440081622624370688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P06LogY) * q11EdgeS004G007082P06LogP6) / ((1 : Rat) - (q11EdgeS004G007082P06LogY ^ 2))))) = N3.frac (-39396664104487956139454825911533768837031975613992504173630151393004613052703692779643618816540233151789650494039678681500603846047374278805499452790588902424053) (432839006746666750237588710535608477546614847463108696336057115482046486683704034034079471619234650722703269594786895884790169729160428418012149204489244340387840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G007082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (432839006746666750237588710535608477546614847463108696336057115482046486683704034034079471619234650722703269594786895884790169729160428418012149204489244340387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (41278744387308764480360861829338882212316021677313680299382888363079689663286593821914622461245980331678702315787019337157265637317698327828612251709865984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-39396664104487956139454825911533768837031975613992504173630151393004613052703692779643618816540233151789650494039678681500603846047374278805499452790588902424053 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 432839006746666750237588710535608477546614847463108696336057115482046486683704034034079471619234650722703269594786895884790169729160428418012149204489244340387840) * (41278744387308764480360861829338882212316021677313680299382888363079689663286593821914622461245980331678702315787019337157265637317698327828612251709865984000000000000000000000 : Int) = (24855086618264317297745073584674072813353038902988337567218859385004734569873078485506726873501398774484376841546879373734075910551770784363381018848082242471660492889231218203 : Int) * 432839006746666750237588710535608477546614847463108696336057115482046486683704034034079471619234650722703269594786895884790169729160428418012149204489244340387840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P06LogY) * q11EdgeS004G007082P06LogP6) / ((1 : Rat) - (q11EdgeS004G007082P06LogY ^ 2))))) + ((q11EdgeS004G007082P06LogK : Rat) * L2.lo)) = N3.frac (24855086618264317297745073584674072813353038902988337567218859385004734569873078485506726873501398774484376841546879373734075910551770784363381018848082242471660492889231218203) (41278744387308764480360861829338882212316021677313680299382888363079689663286593821914622461245980331678702315787019337157265637317698327828612251709865984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (457512188574152249482532888978795116009273848374431193419048826573047729110607363243956247807152582590372737801068084642297338127972090615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7869800122666668186137976555192881409938451772056521751564674826946299757885527891528717665804266376776423083541579925178003085984735062145675440081622624370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (432839006746666750237588710535608477546614847463108696336057115482046486683704034034079471619234650722703269594786895884790169729160428418012149204489244340387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-41642397602844586625869131523583244667441120463808295463844447503835096711602081192659610673064345493099140173471434393389379730180777688 : Int) * 7869800122666668186137976555192881409938451772056521751564674826946299757885527891528717665804266376776423083541579925178003085984735062145675440081622624370688 + (56148326949582856337156657465298775432789580016189518522323627251364286985933842518516035303562695899620816622327584887575457165873596873762099 : Int) * 457512188574152249482532888978795116009273848374431193419048826573047729110607363243956247807152582590372737801068084642297338127972090615) * (432839006746666750237588710535608477546614847463108696336057115482046486683704034034079471619234650722703269594786895884790169729160428418012149204489244340387840 : Int) = (-39396664104487949963138861457419571749799654431127206566776349612157575597104695129572050363817556115025767102143129723210775390013036645505211206694932788593163 : Int) * 457512188574152249482532888978795116009273848374431193419048826573047729110607363243956247807152582590372737801068084642297338127972090615 * 7869800122666668186137976555192881409938451772056521751564674826946299757885527891528717665804266376776423083541579925178003085984735062145675440081622624370688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P06LogY) * q11EdgeS004G007082P06LogP6) / ((1 : Rat) - (q11EdgeS004G007082P06LogY ^ 2))))) = N3.frac (-39396664104487949963138861457419571749799654431127206566776349612157575597104695129572050363817556115025767102143129723210775390013036645505211206694932788593163) (432839006746666750237588710535608477546614847463108696336057115482046486683704034034079471619234650722703269594786895884790169729160428418012149204489244340387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (432839006746666750237588710535608477546614847463108696336057115482046486683704034034079471619234650722703269594786895884790169729160428418012149204489244340387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1003854306077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (432839006746666750237588710535608477546614847463108696336057115482046486683704034034079471619234650722703269594786895884790169729160428418012149204489244340387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-39396664104487949963138861457419571749799654431127206566776349612157575597104695129572050363817556115025767102143129723210775390013036645505211206694932788593163 : Int) * 1003854306077 + (1 : Int) * 432839006746666750237588710535608477546614847463108696336057115482046486683704034034079471619234650722703269594786895884790169729160428418012149204489244340387840) * (432839006746666750237588710535608477546614847463108696336057115482046486683704034034079471619234650722703269594786895884790169729160428418012149204489244340387840 : Int) = (-39396664104056772844978981678870035929422056509683873327229562195288185304941019901797412475781807275750994902183521431011153090056075308694972525023507283231243 : Int) * 432839006746666750237588710535608477546614847463108696336057115482046486683704034034079471619234650722703269594786895884790169729160428418012149204489244340387840 * 1003854306077 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P06LogY) * q11EdgeS004G007082P06LogP6) / ((1 : Rat) - (q11EdgeS004G007082P06LogY ^ 2))))) + ((q11EdgeS004G007082P06LogUp - q11EdgeS004G007082P06LogDown) / q11EdgeS004G007082P06LogDown)) = N3.frac (-39396664104056772844978981678870035929422056509683873327229562195288185304941019901797412475781807275750994902183521431011153090056075308694972525023507283231243) (432839006746666750237588710535608477546614847463108696336057115482046486683704034034079471619234650722703269594786895884790169729160428418012149204489244340387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G007082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (432839006746666750237588710535608477546614847463108696336057115482046486683704034034079471619234650722703269594786895884790169729160428418012149204489244340387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (41278744387308764480360861829338882212316021677313680299382888363079689663286593821914622461245980331678702315787019337157265637317698327828612251709865984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39396664104056772844978981678870035929422056509683873327229562195288185304941019901797412475781807275750994902183521431011153090056075308694972525023507283231243 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 432839006746666750237588710535608477546614847463108696336057115482046486683704034034079471619234650722703269594786895884790169729160428418012149204489244340387840) * (41278744387308764480360861829338882212316021677313680299382888363079689663286593821914622461245980331678702315787019337157265637317698327828612251709865984000000000000000000000 : Int) = (24855086618305438141146856883110275783652521993851016030577471831329992485760790009833838387348952972756389081334495331109807762662260235389850926369925394290014350807444990437 : Int) * 432839006746666750237588710535608477546614847463108696336057115482046486683704034034079471619234650722703269594786895884790169729160428418012149204489244340387840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P06LogY) * q11EdgeS004G007082P06LogP6) / ((1 : Rat) - (q11EdgeS004G007082P06LogY ^ 2))))) + ((q11EdgeS004G007082P06LogUp - q11EdgeS004G007082P06LogDown) / q11EdgeS004G007082P06LogDown)) + ((q11EdgeS004G007082P06LogK : Rat) * L2.hi)) = N3.frac (24855086618305438141146856883110275783652521993851016030577471831329992485760790009833838387348952972756389081334495331109807762662260235389850926369925394290014350807444990437) (41278744387308764480360861829338882212316021677313680299382888363079689663286593821914622461245980331678702315787019337157265637317698327828612251709865984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (41278744387308764480360861829338882212316021677313680299382888363079689663286593821914622461245980331678702315787019337157265637317698327828612251709865984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (662046705920 : Int) * 41278744387308764480360861829338882212316021677313680299382888363079689663286593821914622461245980331678702315787019337157265637317698327828612251709865984000000000000000000000 ≤ (24855086618264317297745073584674072813353038902988337567218859385004734569873078485506726873501398774484376841546879373734075910551770784363381018848082242471660492889231218203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29818465693030404363816985394643427276125152518539250060600504353204334624107180933022069717214824143135201567163691589335266979396344351085580604076324806269089987615971606528 rfl
  have hInt115 : (24855086618264317297745073584674072813353038902988337567218859385004734569873078485506726873501398774484376841546879373734075910551770784363381018848082242471660492889231218203 : Int) * 1099511627776 < ((662046705920 : Int)+1) * 41278744387308764480360861829338882212316021677313680299382888363079689663286593821914622461245980331678702315787019337157265637317698327828612251709865984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11460278694278360116543876434695454936190869158774430238782384009875355039179412888892552744031156188543500748623327747821998657921353976743031647633541177730910012384028393471 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P06LogY) * q11EdgeS004G007082P06LogP6) / ((1 : Rat) - (q11EdgeS004G007082P06LogY ^ 2))))) + ((q11EdgeS004G007082P06LogK : Rat) * L2.lo))) = N3.frac (662046705920) 1099511627776 := root129_rdn_cert (662046705920 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (41278744387308764480360861829338882212316021677313680299382888363079689663286593821914622461245980331678702315787019337157265637317698327828612251709865984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((662046705922 : Int)-1) * 41278744387308764480360861829338882212316021677313680299382888363079689663286593821914622461245980331678702315787019337157265637317698327828612251709865984000000000000000000000 < (24855086618305438141146856883110275783652521993851016030577471831329992485760790009833838387348952972756389081334495331109807762662260235389850926369925394290014350807444990437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33752566769938383528256046728015380509620440175951912649035376630851635109237190789903328514411668003333753071920234205473558644269208105678918483923003414693741374962623578111 rfl
  have hInt119 : (24855086618305438141146856883110275783652521993851016030577471831329992485760790009833838387348952972756389081334495331109807762662260235389850926369925394290014350807444990437 : Int) * 1099511627776 ≤ (662046705922 : Int) * 41278744387308764480360861829338882212316021677313680299382888363079689663286593821914622461245980331678702315787019337157265637317698327828612251709865984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7526177617370380952104815101323501702695581501361767650347511732228054554049403032011293946834312328344949243866785131683706993048490222149693767786862569306258625037376421888 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P06LogY) * q11EdgeS004G007082P06LogP6) / ((1 : Rat) - (q11EdgeS004G007082P06LogY ^ 2))))) + ((q11EdgeS004G007082P06LogUp - q11EdgeS004G007082P06LogDown) / q11EdgeS004G007082P06LogDown)) + ((q11EdgeS004G007082P06LogK : Rat) * L2.hi))) = N3.frac (662046705922) 1099511627776 := root129_rup_cert (662046705922 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G007082P06LogPositive.lo = N3.frac (2586119945) (4294967296) := rfl
  have hBridge122 : q11EdgeS004G007082P06LogPositive.hi = N3.frac (331023352961) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (662046705920 : Int) * 4294967296 = (2586119945 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P06LogY) * q11EdgeS004G007082P06LogP6) / ((1 : Rat) - (q11EdgeS004G007082P06LogY ^ 2))))) + ((q11EdgeS004G007082P06LogK : Rat) * L2.lo))) = q11EdgeS004G007082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (662046705922 : Int) * 549755813888 = (331023352961 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G007082P06LogY * q11EdgeS004G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P06LogY) * q11EdgeS004G007082P06LogP6) / ((1 : Rat) - (q11EdgeS004G007082P06LogY ^ 2))))) + ((q11EdgeS004G007082P06LogUp - q11EdgeS004G007082P06LogDown) / q11EdgeS004G007082P06LogDown)) + ((q11EdgeS004G007082P06LogK : Rat) * L2.hi))) = q11EdgeS004G007082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G007082P06LogValue : QI := ⟨((2586119945 : Rat) / 4294967296), ((331023352961 : Rat) / 549755813888)⟩
theorem q11EdgeS004G007082P06LogValue_exact : logI q11EdgeS004G007082P06LogArgument = q11EdgeS004G007082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G007082P06LogArgument q11EdgeS004G007082P06LogK q11EdgeS004G007082P06LogPositive q11EdgeS004G007082P06LogValue q11EdgeS004G007082P06LogK_exact q11EdgeS004G007082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P06LogArgument = N3.frac (86778794082484745322797217876496008323281) (47523974624823898854523964213232025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (47523974624823898854523964213232025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47523974624823898854523964213232024999999 rfl
  have hInt7 : (0 : Int) * 47523974624823898854523964213232025000000 < (86778794082484745322797217876496008323281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86778794082484745322797217876496008323280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G007082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082P06LogPositive.lo = N3.frac (2586119945) (4294967296) := rfl
  have hBridge10 : q11EdgeS004G007082P06LogPositive.hi = N3.frac (331023352961) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G007082P06LogValue.lo = N3.frac (2586119945) (4294967296) := rfl
  have hBridge12 : q11EdgeS004G007082P06LogValue.hi = N3.frac (331023352961) (549755813888) := rfl
  have hInt13 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2586119945 : Int) * 4294967296 = (2586119945 : Int) * 4294967296 := rfl
  have hBridge16 : q11EdgeS004G007082P06LogPositive.lo = q11EdgeS004G007082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (331023352961 : Int) * 549755813888 = (331023352961 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G007082P06LogPositive.hi = q11EdgeS004G007082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G007082P06AtanMagnitude : Rat := ((260576466941585888841 : Rat) / 137399777870000000000)
def q11EdgeS004G007082P06AtanReduced : Rat := ((137399777870000000000 : Rat) / 260576466941585888841)
def q11EdgeS004G007082P06AtanRatio : Rat := ((14223088798414111159 : Rat) / 658552711753171777682)
def q11EdgeS004G007082P06AtanDown : Rat := ((11873348357 : Rat) / 549755813888)
def q11EdgeS004G007082P06AtanUp : Rat := ((23746696715 : Rat) / 1099511627776)
def q11EdgeS004G007082P06AtanIndex : Nat := 2
theorem q11EdgeS004G007082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G007082P06AtanArgument = q11EdgeS004G007082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G007082P06AtanArgument = N3.frac (260576466941585888841) (137399777870000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (0 : Int) * 137399777870000000000 ≤ (260576466941585888841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 260576466941585888841 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G007082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G007082P06AtanMagnitude = N3.frac (260576466941585888841) (137399777870000000000) := rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (260576466941585888841 : Int) * 137399777870000000000 = (260576466941585888841 : Int) * 137399777870000000000 := rfl
  have hBridge11 : q11EdgeS004G007082P06AtanArgument = q11EdgeS004G007082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G007082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G007082P06AtanMagnitude = q11EdgeS004G007082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G007082P06AtanMagnitude = N3.frac (260576466941585888841) (137399777870000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (1 : Int) * 137399777870000000000 < (260576466941585888841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123176689071585888840 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G007082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (260576466941585888841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (260576466941585888841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 137399777870000000000 * (260576466941585888841 : Int) = (137399777870000000000 : Int) * 1 * (260576466941585888841 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G007082P06AtanMagnitude) = N3.frac (137399777870000000000) (260576466941585888841) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G007082P06AtanReduced = N3.frac (137399777870000000000) (260576466941585888841) := rfl
  have hInt14 : (260576466941585888841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (260576466941585888841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (137399777870000000000 : Int) * 260576466941585888841 = (137399777870000000000 : Int) * 260576466941585888841 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G007082P06AtanMagnitude) = q11EdgeS004G007082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G007082P06AtanIndex_exact : atIdx q11EdgeS004G007082P06AtanReduced = q11EdgeS004G007082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G007082P06AtanReduced = N3.frac (137399777870000000000) (260576466941585888841) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (260576466941585888841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260576466941585888840 rfl
  have hInt12 : (1 : Int) * 260576466941585888841 ≤ (137399777870000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 838621756018414111159 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (260576466941585888841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260576466941585888840 rfl
  have hInt24 : (3 : Int) * 260576466941585888841 ≤ (137399777870000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317468822135242333477 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (260576466941585888841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260576466941585888840 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (137399777870000000000 : Int) * 8 < (5 : Int) * 260576466941585888841 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203684111747929444204 rfl
  have hBridge37 : q11EdgeS004G007082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G007082P06AtanIndex]
theorem q11EdgeS004G007082P06AtanRatio_exact : (q11EdgeS004G007082P06AtanReduced - (q11EdgeS004G007082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G007082P06AtanReduced * ((q11EdgeS004G007082P06AtanIndex : Rat) / 4)) = q11EdgeS004G007082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G007082P06AtanReduced = N3.frac (137399777870000000000) (260576466941585888841) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G007082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G007082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G007082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G007082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (260576466941585888841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (521152933883171777682 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((137399777870000000000 : Int) * 2 - (1 : Int) * 260576466941585888841) * (521152933883171777682 : Int) = (14223088798414111159 : Int) * 260576466941585888841 * 2 := rfl
  have hBridge16 : (q11EdgeS004G007082P06AtanReduced - ((q11EdgeS004G007082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (14223088798414111159) (521152933883171777682) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (260576466941585888841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (260576466941585888841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137399777870000000000 : Int) * (1 : Int) * (260576466941585888841 : Int) = (68699888935000000000 : Int) * 260576466941585888841 * 2 := rfl
  have hBridge22 : (q11EdgeS004G007082P06AtanReduced * ((q11EdgeS004G007082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (68699888935000000000) (260576466941585888841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (260576466941585888841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (260576466941585888841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 260576466941585888841 + (68699888935000000000 : Int) * 1) * (260576466941585888841 : Int) = (329276355876585888841 : Int) * 1 * 260576466941585888841 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G007082P06AtanReduced * ((q11EdgeS004G007082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (329276355876585888841) (260576466941585888841) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (521152933883171777682 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (260576466941585888841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (658552711753171777682 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (329276355876585888841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14223088798414111159 : Int) * 260576466941585888841 * (658552711753171777682 : Int) = (14223088798414111159 : Int) * 521152933883171777682 * (329276355876585888841 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082P06AtanReduced - ((q11EdgeS004G007082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082P06AtanReduced * ((q11EdgeS004G007082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14223088798414111159) (658552711753171777682) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G007082P06AtanRatio = N3.frac (14223088798414111159) (658552711753171777682) := rfl
  have hInt35 : (658552711753171777682 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (658552711753171777682 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14223088798414111159 : Int) * 658552711753171777682 = (14223088798414111159 : Int) * 658552711753171777682 := rfl
  have hBridge38 : ((q11EdgeS004G007082P06AtanReduced - ((q11EdgeS004G007082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082P06AtanReduced * ((q11EdgeS004G007082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G007082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G007082P06AtanDown_exact : rdn q11EdgeS004G007082P06AtanRatio = q11EdgeS004G007082P06AtanDown := by
  have hBridge1 : q11EdgeS004G007082P06AtanRatio = N3.frac (14223088798414111159) (658552711753171777682) := rfl
  have hInt2 : 0 < (658552711753171777682 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23746696714 : Int) * 658552711753171777682 ≤ (14223088798414111159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 562057855601608015436 rfl
  have hInt4 : (14223088798414111159 : Int) * 1099511627776 < ((23746696714 : Int)+1) * 658552711753171777682 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96494856151563762245 rfl
  have hBridge5 : (rdn q11EdgeS004G007082P06AtanRatio) = N3.frac (23746696714) 1099511627776 := root129_rdn_cert (23746696714 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082P06AtanDown = N3.frac (11873348357) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23746696714 : Int) * 549755813888 = (11873348357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G007082P06AtanRatio) = q11EdgeS004G007082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G007082P06AtanUp_exact : rup q11EdgeS004G007082P06AtanRatio = q11EdgeS004G007082P06AtanUp := by
  have hBridge1 : q11EdgeS004G007082P06AtanRatio = N3.frac (14223088798414111159) (658552711753171777682) := rfl
  have hInt2 : 0 < (658552711753171777682 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23746696715 : Int)-1) * 658552711753171777682 < (14223088798414111159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562057855601608015435 rfl
  have hInt4 : (14223088798414111159 : Int) * 1099511627776 ≤ (23746696715 : Int) * 658552711753171777682 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96494856151563762246 rfl
  have hBridge5 : (rup q11EdgeS004G007082P06AtanRatio) = N3.frac (23746696715) 1099511627776 := root129_rup_cert (23746696715 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082P06AtanUp = N3.frac (23746696715) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23746696715 : Int) * 1099511627776 = (23746696715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G007082P06AtanRatio) = q11EdgeS004G007082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G007082P06AtanH0 : Rat := ((8736430688476453272802136093417926830270861785670601735494663084468812173730866304723213014759754004016220839897282418077 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G007082P06AtanH1 : Rat := ((9634276548138557362493659349942407748581935391859749595115924784908238895338225509818766992815067 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G007082P06AtanH2 : Rat := ((19125268907832779907072779888775595481627903093816341525154014110026233837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G007082P06AtanH3 : Rat := ((9039761855349770056223165231034927820544292068815 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G007082P06AtanH4 : Rat := ((3323277216329370159046943 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G007082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082P06AtanP1 : Rat := ((140976401206674599449 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G007082P06AtanP2 : Rat := ((19874345697185283459587596155404591103601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G007082P06AtanP3 : Rat := ((2801813732726539528574213355978167366809303342873365536515849 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G007082P06AtanP4 : Rat := ((394989616891227190864594360051874705365476228719951897650528002469423075115167201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G007082P06AtanP5 : Rat := ((55684214703328338698938935479008980624945919968936346147718961979328696769815029429768621811337472249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G007082P06AtanP6 : Rat := ((7850160192895024680527934410335707426618242634989177584862363481959026718728666907530563926910034623708332773026228190801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G007082P06AtanH6_exact : hsum (-q11EdgeS004G007082P06AtanDown ^ 2) 6 0 = q11EdgeS004G007082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G007082P06AtanDown = N3.frac (11873348357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11873348357 : Int) * (11873348357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140976401206674599449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P06AtanDown ^ 2) = (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) := pow_two q11EdgeS004G007082P06AtanDown
  have hBridge8 : (q11EdgeS004G007082P06AtanDown ^ 2) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P06AtanDown ^ 2)) = N3.frac (-140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G007082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G007082P06AtanH5_exact : hsum (-q11EdgeS004G007082P06AtanDown ^ 2) 5 1 = q11EdgeS004G007082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G007082P06AtanDown = N3.frac (11873348357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11873348357 : Int) * (11873348357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140976401206674599449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P06AtanDown ^ 2) = (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) := pow_two q11EdgeS004G007082P06AtanDown
  have hBridge8 : (q11EdgeS004G007082P06AtanDown ^ 2) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P06AtanDown ^ 2)) = N3.frac (-140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-140976401206674599449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P06AtanDown ^ 2)) * q11EdgeS004G007082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082P06AtanDown ^ 2)) * q11EdgeS004G007082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082P06AtanDown ^ 2)) * q11EdgeS004G007082P06AtanH6)) = q11EdgeS004G007082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P06AtanDown ^ 2) 5 0 q11EdgeS004G007082P06AtanH6 q11EdgeS004G007082P06AtanH5 q11EdgeS004G007082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1ac01c58722da102 : q11EdgeS004G007082P06AtanH4 = N3.frac (3323277216329370159046943) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G007082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P06AtanH4_exact : hsum (-q11EdgeS004G007082P06AtanDown ^ 2) 4 2 = q11EdgeS004G007082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G007082P06AtanDown = N3.frac (11873348357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11873348357 : Int) * (11873348357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140976401206674599449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P06AtanDown ^ 2) = (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) := pow_two q11EdgeS004G007082P06AtanDown
  have hBridge8 : (q11EdgeS004G007082P06AtanDown ^ 2) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P06AtanDown ^ 2)) = N3.frac (-140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P06AtanH4 = N3.frac (3323277216329370159046943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1ac01c58722da102
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-140976401206674599449 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-140976401206674599449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P06AtanDown ^ 2)) * q11EdgeS004G007082P06AtanH5) = N3.frac (-140976401206674599449) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-140976401206674599449 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323277216329370159046943 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082P06AtanDown ^ 2)) * q11EdgeS004G007082P06AtanH5)) = N3.frac (3323277216329370159046943) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323277216329370159046943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323277216329370159046943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082P06AtanDown ^ 2)) * q11EdgeS004G007082P06AtanH5)) = q11EdgeS004G007082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P06AtanDown ^ 2) 4 1 q11EdgeS004G007082P06AtanH5 q11EdgeS004G007082P06AtanH4 q11EdgeS004G007082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b1c12262b617bfa2 : q11EdgeS004G007082P06AtanH3 = N3.frac (9039761855349770056223165231034927820544292068815) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G007082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P06AtanH3_exact : hsum (-q11EdgeS004G007082P06AtanDown ^ 2) 3 3 = q11EdgeS004G007082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G007082P06AtanDown = N3.frac (11873348357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11873348357 : Int) * (11873348357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140976401206674599449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P06AtanDown ^ 2) = (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) := pow_two q11EdgeS004G007082P06AtanDown
  have hBridge8 : (q11EdgeS004G007082P06AtanDown ^ 2) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P06AtanDown ^ 2)) = N3.frac (-140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P06AtanH3 = N3.frac (9039761855349770056223165231034927820544292068815) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b1c12262b617bfa2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P06AtanH4 = N3.frac (3323277216329370159046943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1ac01c58722da102
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-140976401206674599449 : Int) * (3323277216329370159046943 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-468503662170250023162095913867623368112934407 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P06AtanDown ^ 2)) * q11EdgeS004G007082P06AtanH4) = N3.frac (-468503662170250023162095913867623368112934407) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-468503662170250023162095913867623368112934407 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9039761855349770056223165231034927820544292068815 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082P06AtanDown ^ 2)) * q11EdgeS004G007082P06AtanH4)) = N3.frac (9039761855349770056223165231034927820544292068815) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9039761855349770056223165231034927820544292068815 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9039761855349770056223165231034927820544292068815 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082P06AtanDown ^ 2)) * q11EdgeS004G007082P06AtanH4)) = q11EdgeS004G007082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P06AtanDown ^ 2) 3 2 q11EdgeS004G007082P06AtanH4 q11EdgeS004G007082P06AtanH3 q11EdgeS004G007082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_798341ced02daeda : q11EdgeS004G007082P06AtanH2 = N3.frac (19125268907832779907072779888775595481627903093816341525154014110026233837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G007082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P06AtanH2_exact : hsum (-q11EdgeS004G007082P06AtanDown ^ 2) 2 4 = q11EdgeS004G007082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G007082P06AtanDown = N3.frac (11873348357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11873348357 : Int) * (11873348357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140976401206674599449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P06AtanDown ^ 2) = (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) := pow_two q11EdgeS004G007082P06AtanDown
  have hBridge8 : (q11EdgeS004G007082P06AtanDown ^ 2) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P06AtanDown ^ 2)) = N3.frac (-140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P06AtanH2 = N3.frac (19125268907832779907072779888775595481627903093816341525154014110026233837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_798341ced02daeda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P06AtanH3 = N3.frac (9039761855349770056223165231034927820544292068815) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b1c12262b617bfa2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-140976401206674599449 : Int) * (9039761855349770056223165231034927820544292068815 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1274393094132582339272672291263814513314195407994001151300607669082935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P06AtanDown ^ 2)) * q11EdgeS004G007082P06AtanH3) = N3.frac (-1274393094132582339272672291263814513314195407994001151300607669082935) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1274393094132582339272672291263814513314195407994001151300607669082935 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19125268907832779907072779888775595481627903093816341525154014110026233837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082P06AtanDown ^ 2)) * q11EdgeS004G007082P06AtanH3)) = N3.frac (19125268907832779907072779888775595481627903093816341525154014110026233837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19125268907832779907072779888775595481627903093816341525154014110026233837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19125268907832779907072779888775595481627903093816341525154014110026233837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082P06AtanDown ^ 2)) * q11EdgeS004G007082P06AtanH3)) = q11EdgeS004G007082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P06AtanDown ^ 2) 2 3 q11EdgeS004G007082P06AtanH3 q11EdgeS004G007082P06AtanH2 q11EdgeS004G007082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2bc854ccdbdbe9fe : q11EdgeS004G007082P06AtanH1 = N3.frac (9634276548138557362493659349942407748581935391859749595115924784908238895338225509818766992815067) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G007082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P06AtanH1_exact : hsum (-q11EdgeS004G007082P06AtanDown ^ 2) 1 5 = q11EdgeS004G007082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G007082P06AtanDown = N3.frac (11873348357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11873348357 : Int) * (11873348357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140976401206674599449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P06AtanDown ^ 2) = (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) := pow_two q11EdgeS004G007082P06AtanDown
  have hBridge8 : (q11EdgeS004G007082P06AtanDown ^ 2) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P06AtanDown ^ 2)) = N3.frac (-140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P06AtanH1 = N3.frac (9634276548138557362493659349942407748581935391859749595115924784908238895338225509818766992815067) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2bc854ccdbdbe9fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P06AtanH2 = N3.frac (19125268907832779907072779888775595481627903093816341525154014110026233837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_798341ced02daeda
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-140976401206674599449 : Int) * (19125268907832779907072779888775595481627903093816341525154014110026233837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-2696211582736173312004988439751205973235402366554894293579344133416508086148846730143985355813 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P06AtanDown ^ 2)) * q11EdgeS004G007082P06AtanH2) = N3.frac (-2696211582736173312004988439751205973235402366554894293579344133416508086148846730143985355813) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-2696211582736173312004988439751205973235402366554894293579344133416508086148846730143985355813 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9634276548138557362493659349942407748581935391859749595115924784908238895338225509818766992815067 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082P06AtanDown ^ 2)) * q11EdgeS004G007082P06AtanH2)) = N3.frac (9634276548138557362493659349942407748581935391859749595115924784908238895338225509818766992815067) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9634276548138557362493659349942407748581935391859749595115924784908238895338225509818766992815067 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9634276548138557362493659349942407748581935391859749595115924784908238895338225509818766992815067 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082P06AtanDown ^ 2)) * q11EdgeS004G007082P06AtanH2)) = q11EdgeS004G007082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P06AtanDown ^ 2) 1 4 q11EdgeS004G007082P06AtanH2 q11EdgeS004G007082P06AtanH1 q11EdgeS004G007082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_548efdb6beb81dc0 : q11EdgeS004G007082P06AtanH0 = N3.frac (8736430688476453272802136093417926830270861785670601735494663084468812173730866304723213014759754004016220839897282418077) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G007082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P06AtanH0_exact : hsum (-q11EdgeS004G007082P06AtanDown ^ 2) 0 6 = q11EdgeS004G007082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G007082P06AtanDown = N3.frac (11873348357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11873348357 : Int) * (11873348357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140976401206674599449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P06AtanDown ^ 2) = (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) := pow_two q11EdgeS004G007082P06AtanDown
  have hBridge8 : (q11EdgeS004G007082P06AtanDown ^ 2) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P06AtanDown ^ 2)) = N3.frac (-140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P06AtanH0 = N3.frac (8736430688476453272802136093417926830270861785670601735494663084468812173730866304723213014759754004016220839897282418077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_548efdb6beb81dc0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P06AtanH1 = N3.frac (9634276548138557362493659349942407748581935391859749595115924784908238895338225509818766992815067) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2bc854ccdbdbe9fe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-140976401206674599449 : Int) * (9634276548138557362493659349942407748581935391859749595115924784908238895338225509818766992815067 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1358205635986437312863839189920967143621194947815717589550460856719086316355120464014669923524888489056983233157098083 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P06AtanDown ^ 2)) * q11EdgeS004G007082P06AtanH1) = N3.frac (-1358205635986437312863839189920967143621194947815717589550460856719086316355120464014669923524888489056983233157098083) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1358205635986437312863839189920967143621194947815717589550460856719086316355120464014669923524888489056983233157098083 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736430688476453272802136093417926830270861785670601735494663084468812173730866304723213014759754004016220839897282418077 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082P06AtanDown ^ 2)) * q11EdgeS004G007082P06AtanH1)) = N3.frac (8736430688476453272802136093417926830270861785670601735494663084468812173730866304723213014759754004016220839897282418077) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736430688476453272802136093417926830270861785670601735494663084468812173730866304723213014759754004016220839897282418077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736430688476453272802136093417926830270861785670601735494663084468812173730866304723213014759754004016220839897282418077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082P06AtanDown ^ 2)) * q11EdgeS004G007082P06AtanH1)) = q11EdgeS004G007082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P06AtanDown ^ 2) 0 5 q11EdgeS004G007082P06AtanH1 q11EdgeS004G007082P06AtanH0 q11EdgeS004G007082P06AtanH1_exact hBridge33
theorem q11EdgeS004G007082P06AtanP0_exact : (q11EdgeS004G007082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G007082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G007082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e8dcf14760b7b8a6 : q11EdgeS004G007082P06AtanP1 = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G007082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P06AtanP1_exact : (q11EdgeS004G007082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G007082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G007082P06AtanP1 = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e8dcf14760b7b8a6
  have hBridge2 : q11EdgeS004G007082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082P06AtanDown = N3.frac (11873348357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11873348357 : Int) * (11873348357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140976401206674599449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P06AtanDown ^ 2) = (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) := pow_two q11EdgeS004G007082P06AtanDown
  have hBridge10 : (q11EdgeS004G007082P06AtanDown ^ 2) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (140976401206674599449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140976401206674599449 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P06AtanP0 * (q11EdgeS004G007082P06AtanDown ^ 2)) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (140976401206674599449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (140976401206674599449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P06AtanP0 * (q11EdgeS004G007082P06AtanDown ^ 2)) = q11EdgeS004G007082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P06AtanDown ^ 2) 0 q11EdgeS004G007082P06AtanP0 q11EdgeS004G007082P06AtanP1 q11EdgeS004G007082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cd23e533dba8a070 : q11EdgeS004G007082P06AtanP2 = N3.frac (19874345697185283459587596155404591103601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G007082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P06AtanP2_exact : (q11EdgeS004G007082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G007082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G007082P06AtanP2 = N3.frac (19874345697185283459587596155404591103601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cd23e533dba8a070
  have hBridge2 : q11EdgeS004G007082P06AtanP1 = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e8dcf14760b7b8a6
  have hBridge3 : q11EdgeS004G007082P06AtanDown = N3.frac (11873348357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11873348357 : Int) * (11873348357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140976401206674599449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P06AtanDown ^ 2) = (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) := pow_two q11EdgeS004G007082P06AtanDown
  have hBridge10 : (q11EdgeS004G007082P06AtanDown ^ 2) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (140976401206674599449 : Int) * (140976401206674599449 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (19874345697185283459587596155404591103601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P06AtanP1 * (q11EdgeS004G007082P06AtanDown ^ 2)) = N3.frac (19874345697185283459587596155404591103601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19874345697185283459587596155404591103601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (19874345697185283459587596155404591103601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P06AtanP1 * (q11EdgeS004G007082P06AtanDown ^ 2)) = q11EdgeS004G007082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P06AtanDown ^ 2) 1 q11EdgeS004G007082P06AtanP1 q11EdgeS004G007082P06AtanP2 q11EdgeS004G007082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_48c1907ad5af30a1 : q11EdgeS004G007082P06AtanP3 = N3.frac (2801813732726539528574213355978167366809303342873365536515849) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G007082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P06AtanP3_exact : (q11EdgeS004G007082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G007082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G007082P06AtanP3 = N3.frac (2801813732726539528574213355978167366809303342873365536515849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_48c1907ad5af30a1
  have hBridge2 : q11EdgeS004G007082P06AtanP2 = N3.frac (19874345697185283459587596155404591103601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cd23e533dba8a070
  have hBridge3 : q11EdgeS004G007082P06AtanDown = N3.frac (11873348357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11873348357 : Int) * (11873348357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140976401206674599449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P06AtanDown ^ 2) = (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) := pow_two q11EdgeS004G007082P06AtanDown
  have hBridge10 : (q11EdgeS004G007082P06AtanDown ^ 2) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19874345697185283459587596155404591103601 : Int) * (140976401206674599449 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2801813732726539528574213355978167366809303342873365536515849 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P06AtanP2 * (q11EdgeS004G007082P06AtanDown ^ 2)) = N3.frac (2801813732726539528574213355978167366809303342873365536515849) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2801813732726539528574213355978167366809303342873365536515849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2801813732726539528574213355978167366809303342873365536515849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P06AtanP2 * (q11EdgeS004G007082P06AtanDown ^ 2)) = q11EdgeS004G007082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P06AtanDown ^ 2) 2 q11EdgeS004G007082P06AtanP2 q11EdgeS004G007082P06AtanP3 q11EdgeS004G007082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2d46514461cc053f : q11EdgeS004G007082P06AtanP4 = N3.frac (394989616891227190864594360051874705365476228719951897650528002469423075115167201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G007082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P06AtanP4_exact : (q11EdgeS004G007082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G007082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G007082P06AtanP4 = N3.frac (394989616891227190864594360051874705365476228719951897650528002469423075115167201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2d46514461cc053f
  have hBridge2 : q11EdgeS004G007082P06AtanP3 = N3.frac (2801813732726539528574213355978167366809303342873365536515849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_48c1907ad5af30a1
  have hBridge3 : q11EdgeS004G007082P06AtanDown = N3.frac (11873348357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11873348357 : Int) * (11873348357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140976401206674599449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P06AtanDown ^ 2) = (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) := pow_two q11EdgeS004G007082P06AtanDown
  have hBridge10 : (q11EdgeS004G007082P06AtanDown ^ 2) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2801813732726539528574213355978167366809303342873365536515849 : Int) * (140976401206674599449 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (394989616891227190864594360051874705365476228719951897650528002469423075115167201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P06AtanP3 * (q11EdgeS004G007082P06AtanDown ^ 2)) = N3.frac (394989616891227190864594360051874705365476228719951897650528002469423075115167201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (394989616891227190864594360051874705365476228719951897650528002469423075115167201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (394989616891227190864594360051874705365476228719951897650528002469423075115167201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P06AtanP3 * (q11EdgeS004G007082P06AtanDown ^ 2)) = q11EdgeS004G007082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P06AtanDown ^ 2) 3 q11EdgeS004G007082P06AtanP3 q11EdgeS004G007082P06AtanP4 q11EdgeS004G007082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_29f9d06ccaf83f73 : q11EdgeS004G007082P06AtanP5 = N3.frac (55684214703328338698938935479008980624945919968936346147718961979328696769815029429768621811337472249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G007082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P06AtanP5_exact : (q11EdgeS004G007082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G007082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G007082P06AtanP5 = N3.frac (55684214703328338698938935479008980624945919968936346147718961979328696769815029429768621811337472249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_29f9d06ccaf83f73
  have hBridge2 : q11EdgeS004G007082P06AtanP4 = N3.frac (394989616891227190864594360051874705365476228719951897650528002469423075115167201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2d46514461cc053f
  have hBridge3 : q11EdgeS004G007082P06AtanDown = N3.frac (11873348357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11873348357 : Int) * (11873348357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140976401206674599449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P06AtanDown ^ 2) = (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) := pow_two q11EdgeS004G007082P06AtanDown
  have hBridge10 : (q11EdgeS004G007082P06AtanDown ^ 2) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (394989616891227190864594360051874705365476228719951897650528002469423075115167201 : Int) * (140976401206674599449 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (55684214703328338698938935479008980624945919968936346147718961979328696769815029429768621811337472249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P06AtanP4 * (q11EdgeS004G007082P06AtanDown ^ 2)) = N3.frac (55684214703328338698938935479008980624945919968936346147718961979328696769815029429768621811337472249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55684214703328338698938935479008980624945919968936346147718961979328696769815029429768621811337472249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (55684214703328338698938935479008980624945919968936346147718961979328696769815029429768621811337472249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P06AtanP4 * (q11EdgeS004G007082P06AtanDown ^ 2)) = q11EdgeS004G007082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P06AtanDown ^ 2) 4 q11EdgeS004G007082P06AtanP4 q11EdgeS004G007082P06AtanP5 q11EdgeS004G007082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_649eeb69a49febff : q11EdgeS004G007082P06AtanP6 = N3.frac (7850160192895024680527934410335707426618242634989177584862363481959026718728666907530563926910034623708332773026228190801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G007082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P06AtanP6_exact : (q11EdgeS004G007082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G007082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G007082P06AtanP6 = N3.frac (7850160192895024680527934410335707426618242634989177584862363481959026718728666907530563926910034623708332773026228190801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_649eeb69a49febff
  have hBridge2 : q11EdgeS004G007082P06AtanP5 = N3.frac (55684214703328338698938935479008980624945919968936346147718961979328696769815029429768621811337472249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_29f9d06ccaf83f73
  have hBridge3 : q11EdgeS004G007082P06AtanDown = N3.frac (11873348357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11873348357 : Int) * (11873348357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140976401206674599449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P06AtanDown ^ 2) = (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanDown) := pow_two q11EdgeS004G007082P06AtanDown
  have hBridge10 : (q11EdgeS004G007082P06AtanDown ^ 2) = N3.frac (140976401206674599449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55684214703328338698938935479008980624945919968936346147718961979328696769815029429768621811337472249 : Int) * (140976401206674599449 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7850160192895024680527934410335707426618242634989177584862363481959026718728666907530563926910034623708332773026228190801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P06AtanP5 * (q11EdgeS004G007082P06AtanDown ^ 2)) = N3.frac (7850160192895024680527934410335707426618242634989177584862363481959026718728666907530563926910034623708332773026228190801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7850160192895024680527934410335707426618242634989177584862363481959026718728666907530563926910034623708332773026228190801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7850160192895024680527934410335707426618242634989177584862363481959026718728666907530563926910034623708332773026228190801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P06AtanP5 * (q11EdgeS004G007082P06AtanDown ^ 2)) = q11EdgeS004G007082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P06AtanDown ^ 2) 5 q11EdgeS004G007082P06AtanP5 q11EdgeS004G007082P06AtanP6 q11EdgeS004G007082P06AtanP5_exact hBridge19
def q11EdgeS004G007082P06AtanSeries : QI := ⟨((31350675833935983817333112271860085192030746178452674277599354174998810875897556274226111127885574322728168283859418729956482458545858486291522875277823631 : Rat) / (3465 * 2 ^ 507)), ((31350675835256401142437109817578124655539868407510613030381888244779501044069345757381339570530167676917558138585356040138254547087119825274311985769623921 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS004G007082P06AtanShifted : QI := ⟨((67184530210174974781098078258739104761977512228038371016762409434392815199060230318768359681369345588979617964437079729794561047425497409794817992160200266033574330635103 : Rat) / (330448150634765625 * 2 ^ 507)), ((13436906042060179918045097290620580510228170218346987625150685529724512408548378363381609743433788753812220319230081090344466205584295282390726239349151094838928692660461 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS004G007082P06AtanPositive : QI := ⟨((30060263764243337453448608816398271760147116766951852815594097986412463917669886458975297460029040557122794753632473549097821233304925149188119486271745359757459753350931 : Rat) / (66089630126953125 * 2 ^ 507)), ((150301318821342612077062731234873231027130105700134763746924317270409450434445620440382698772745472189613336481291053446941279367266087880792705179030920977097890808851617 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS004G007082P06AtanValue : QI := ⟨((1193579883373 : Rat) / 1099511627776), ((1193579883375 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bdae2c089e1f0c0a : q11EdgeS004G007082P06AtanSeries.lo = N3.frac (31350675833935983817333112271860085192030746178452674277599354174998810875897556274226111127885574322728168283859418729956482458545858486291522875277823631) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G007082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a803113c49bcd3a9 : q11EdgeS004G007082P06AtanSeries.hi = N3.frac (31350675835256401142437109817578124655539868407510613030381888244779501044069345757381339570530167676917558138585356040138254547087119825274311985769623921) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G007082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P06AtanSeries_exact : atser q11EdgeS004G007082P06AtanRatio = q11EdgeS004G007082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G007082P06AtanRatio q11EdgeS004G007082P06AtanDown q11EdgeS004G007082P06AtanUp q11EdgeS004G007082P06AtanH0 q11EdgeS004G007082P06AtanP6 q11EdgeS004G007082P06AtanSeries
    q11EdgeS004G007082P06AtanDown_exact q11EdgeS004G007082P06AtanUp_exact q11EdgeS004G007082P06AtanH0_exact q11EdgeS004G007082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P06AtanDown = N3.frac (11873348357) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G007082P06AtanUp = N3.frac (23746696715) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082P06AtanH0 = N3.frac (8736430688476453272802136093417926830270861785670601735494663084468812173730866304723213014759754004016220839897282418077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_548efdb6beb81dc0
  have hBridge7 : q11EdgeS004G007082P06AtanP6 = N3.frac (7850160192895024680527934410335707426618242634989177584862363481959026718728666907530563926910034623708332773026228190801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_649eeb69a49febff
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (11873348357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11873348357 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G007082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11873348357 : Int) * (8736430688476453272802136093417926830270861785670601735494663084468812173730866304723213014759754004016220839897282418077 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (103730684961066275299812515370874140044542754647866125259336906516246323240708979999372022588558741953310167110743558247439535049489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanH0) = N3.frac (103730684961066275299812515370874140044542754647866125259336906516246323240708979999372022588558741953310167110743558247439535049489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11873348357 : Int) * (7850160192895024680527934410335707426618242634989177584862363481959026718728666907530563926910034623708332773026228190801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (93207686628496944364020799923563235592270409256376102390006771519655009032136118355328292128860727686220446177820220407154135863957 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanP6) = N3.frac (93207686628496944364020799923563235592270409256376102390006771519655009032136118355328292128860727686220446177820220407154135863957) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (93207686628496944364020799923563235592270409256376102390006771519655009032136118355328292128860727686220446177820220407154135863957 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7169822048345918797232369224889479660943877635105854030000520886127308387087393719640637856066209822016957398293863108242625835689 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanP6) / (13 : Rat)) = N3.frac (7169822048345918797232369224889479660943877635105854030000520886127308387087393719640637856066209822016957398293863108242625835689) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((103730684961066275299812515370874140044542754647866125259336906516246323240708979999372022588558741953310167110743558247439535049489 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (7169822048345918797232369224889479660943877635105854030000520886127308387087393719640637856066209822016957398293863108242625835689 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (31350675833935983817333112271860085192030746178452674277599354174998810875897556274226111127885574322728168283859418729956482458545858486291522875277823631 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanH0) - ((q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanP6) / (13 : Rat))) = N3.frac (31350675833935983817333112271860085192030746178452674277599354174998810875897556274226111127885574322728168283859418729956482458545858486291522875277823631) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((103730684961066275299812515370874140044542754647866125259336906516246323240708979999372022588558741953310167110743558247439535049489 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (7169822048345918797232369224889479660943877635105854030000520886127308387087393719640637856066209822016957398293863108242625835689 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (31350675833935983817382799138655122409295566497181158371649695247010094444325459883966973375008089961205277904201957564023059973316034957631644272319148401 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanH0) + ((q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanP6) / (13 : Rat))) = N3.frac (31350675833935983817382799138655122409295566497181158371649695247010094444325459883966973375008089961205277904201957564023059973316034957631644272319148401) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23746696715 : Int) * 549755813888 - (11873348357 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G007082P06AtanUp - q11EdgeS004G007082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((31350675833935983817382799138655122409295566497181158371649695247010094444325459883966973375008089961205277904201957564023059973316034957631644272319148401 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (31350675835256401142437109817578124655539868407510613030381888244779501044069345757381339570530167676917558138585356040138254547087119825274311985769623921 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanH0) + ((q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G007082P06AtanUp - q11EdgeS004G007082P06AtanDown)) = N3.frac (31350675835256401142437109817578124655539868407510613030381888244779501044069345757381339570530167676917558138585356040138254547087119825274311985769623921) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G007082P06AtanSeries.lo = N3.frac (31350675833935983817333112271860085192030746178452674277599354174998810875897556274226111127885574322728168283859418729956482458545858486291522875277823631) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bdae2c089e1f0c0a
  have hBridge52 : q11EdgeS004G007082P06AtanSeries.hi = N3.frac (31350675835256401142437109817578124655539868407510613030381888244779501044069345757381339570530167676917558138585356040138254547087119825274311985769623921) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a803113c49bcd3a9
  have hInt53 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (31350675833935983817333112271860085192030746178452674277599354174998810875897556274226111127885574322728168283859418729956482458545858486291522875277823631 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (31350675833935983817333112271860085192030746178452674277599354174998810875897556274226111127885574322728168283859418729956482458545858486291522875277823631 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanH0) - ((q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanP6) / (13 : Rat))) = q11EdgeS004G007082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (31350675835256401142437109817578124655539868407510613030381888244779501044069345757381339570530167676917558138585356040138254547087119825274311985769623921 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (31350675835256401142437109817578124655539868407510613030381888244779501044069345757381339570530167676917558138585356040138254547087119825274311985769623921 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanH0) + ((q11EdgeS004G007082P06AtanDown * q11EdgeS004G007082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G007082P06AtanUp - q11EdgeS004G007082P06AtanDown)) = q11EdgeS004G007082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e57365f7d23307ef : q11EdgeS004G007082P06AtanShifted.lo = N3.frac (67184530210174974781098078258739104761977512228038371016762409434392815199060230318768359681369345588979617964437079729794561047425497409794817992160200266033574330635103) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G007082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17e820403d225d57 : q11EdgeS004G007082P06AtanShifted.hi = N3.frac (13436906042060179918045097290620580510228170218346987625150685529724512408548378363381609743433788753812220319230081090344466205584295282390726239349151094838928692660461) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G007082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P06AtanShifted_exact : atanS q11EdgeS004G007082P06AtanReduced = q11EdgeS004G007082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G007082P06AtanReduced q11EdgeS004G007082P06AtanRatio q11EdgeS004G007082P06AtanIndex q11EdgeS004G007082P06AtanSeries q11EdgeS004G007082P06AtanShifted
    q11EdgeS004G007082P06AtanIndex_exact q11EdgeS004G007082P06AtanRatio_exact q11EdgeS004G007082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G007082P06AtanSeries.lo = N3.frac (31350675833935983817333112271860085192030746178452674277599354174998810875897556274226111127885574322728168283859418729956482458545858486291522875277823631) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bdae2c089e1f0c0a
  have hBridge9 : q11EdgeS004G007082P06AtanSeries.hi = N3.frac (31350675835256401142437109817578124655539868407510613030381888244779501044069345757381339570530167676917558138585356040138254547087119825274311985769623921) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a803113c49bcd3a9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((463647609000806116214 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (31350675833935983817333112271860085192030746178452674277599354174998810875897556274226111127885574322728168283859418729956482458545858486291522875277823631 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (67184530210174974781098078258739104761977512228038371016762409434392815199060230318768359681369345588979617964437079729794561047425497409794817992160200266033574330635103 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G007082P06AtanSeries.lo) = N3.frac (67184530210174974781098078258739104761977512228038371016762409434392815199060230318768359681369345588979617964437079729794561047425497409794817992160200266033574330635103) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((463647609000806116215 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (31350675835256401142437109817578124655539868407510613030381888244779501044069345757381339570530167676917558138585356040138254547087119825274311985769623921 : Int) * 1000000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (13436906042060179918045097290620580510228170218346987625150685529724512408548378363381609743433788753812220319230081090344466205584295282390726239349151094838928692660461 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G007082P06AtanSeries.hi) = N3.frac (13436906042060179918045097290620580510228170218346987625150685529724512408548378363381609743433788753812220319230081090344466205584295282390726239349151094838928692660461) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G007082P06AtanShifted.lo = N3.frac (67184530210174974781098078258739104761977512228038371016762409434392815199060230318768359681369345588979617964437079729794561047425497409794817992160200266033574330635103) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e57365f7d23307ef
  have hBridge21 : q11EdgeS004G007082P06AtanShifted.hi = N3.frac (13436906042060179918045097290620580510228170218346987625150685529724512408548378363381609743433788753812220319230081090344466205584295282390726239349151094838928692660461) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17e820403d225d57
  have hInt22 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (67184530210174974781098078258739104761977512228038371016762409434392815199060230318768359681369345588979617964437079729794561047425497409794817992160200266033574330635103 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (67184530210174974781098078258739104761977512228038371016762409434392815199060230318768359681369345588979617964437079729794561047425497409794817992160200266033574330635103 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G007082P06AtanSeries.lo) = q11EdgeS004G007082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt27 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt28 : (13436906042060179918045097290620580510228170218346987625150685529724512408548378363381609743433788753812220319230081090344466205584295282390726239349151094838928692660461 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (13436906042060179918045097290620580510228170218346987625150685529724512408548378363381609743433788753812220319230081090344466205584295282390726239349151094838928692660461 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G007082P06AtanSeries.hi) = q11EdgeS004G007082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G007082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_30c275e7823881de : q11EdgeS004G007082P06AtanPositive.lo = N3.frac (30060263764243337453448608816398271760147116766951852815594097986412463917669886458975297460029040557122794753632473549097821233304925149188119486271745359757459753350931) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G007082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef07d86d787da124 : q11EdgeS004G007082P06AtanPositive.hi = N3.frac (150301318821342612077062731234873231027130105700134763746924317270409450434445620440382698772745472189613336481291053446941279367266087880792705179030920977097890808851617) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G007082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P06AtanPositive_exact : atanP q11EdgeS004G007082P06AtanMagnitude = q11EdgeS004G007082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G007082P06AtanMagnitude q11EdgeS004G007082P06AtanReduced q11EdgeS004G007082P06AtanShifted q11EdgeS004G007082P06AtanPositive
    q11EdgeS004G007082P06AtanReduced_exact q11EdgeS004G007082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P06AtanMagnitude = N3.frac (260576466941585888841) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (1 : Int) * 137399777870000000000 < (260576466941585888841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123176689071585888840 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G007082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G007082P06AtanShifted.lo = N3.frac (67184530210174974781098078258739104761977512228038371016762409434392815199060230318768359681369345588979617964437079729794561047425497409794817992160200266033574330635103) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e57365f7d23307ef
  have hBridge24 : q11EdgeS004G007082P06AtanShifted.hi = N3.frac (13436906042060179918045097290620580510228170218346987625150685529724512408548378363381609743433788753812220319230081090344466205584295282390726239349151094838928692660461) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17e820403d225d57
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) - (13436906042060179918045097290620580510228170218346987625150685529724512408548378363381609743433788753812220319230081090344466205584295282390726239349151094838928692660461 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (30060263764243337453448608816398271760147116766951852815594097986412463917669886458975297460029040557122794753632473549097821233304925149188119486271745359757459753350931 : Int) * 100000000000000000000 * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082P06AtanShifted.hi) = N3.frac (30060263764243337453448608816398271760147116766951852815594097986412463917669886458975297460029040557122794753632473549097821233304925149188119486271745359757459753350931) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (67184530210174974781098078258739104761977512228038371016762409434392815199060230318768359681369345588979617964437079729794561047425497409794817992160200266033574330635103 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (150301318821342612077062731234873231027130105700134763746924317270409450434445620440382698772745472189613336481291053446941279367266087880792705179030920977097890808851617 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082P06AtanShifted.lo) = N3.frac (150301318821342612077062731234873231027130105700134763746924317270409450434445620440382698772745472189613336481291053446941279367266087880792705179030920977097890808851617) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G007082P06AtanPositive.lo = N3.frac (30060263764243337453448608816398271760147116766951852815594097986412463917669886458975297460029040557122794753632473549097821233304925149188119486271745359757459753350931) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30c275e7823881de
  have hBridge46 : q11EdgeS004G007082P06AtanPositive.hi = N3.frac (150301318821342612077062731234873231027130105700134763746924317270409450434445620440382698772745472189613336481291053446941279367266087880792705179030920977097890808851617) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef07d86d787da124
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (30060263764243337453448608816398271760147116766951852815594097986412463917669886458975297460029040557122794753632473549097821233304925149188119486271745359757459753350931 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (30060263764243337453448608816398271760147116766951852815594097986412463917669886458975297460029040557122794753632473549097821233304925149188119486271745359757459753350931 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082P06AtanShifted.hi) = q11EdgeS004G007082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (150301318821342612077062731234873231027130105700134763746924317270409450434445620440382698772745472189613336481291053446941279367266087880792705179030920977097890808851617 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (150301318821342612077062731234873231027130105700134763746924317270409450434445620440382698772745472189613336481291053446941279367266087880792705179030920977097890808851617 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082P06AtanShifted.lo) = q11EdgeS004G007082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G007082P06AtanValue_exact : atanI q11EdgeS004G007082P06AtanArgument = q11EdgeS004G007082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G007082P06AtanArgument q11EdgeS004G007082P06AtanMagnitude q11EdgeS004G007082P06AtanPositive q11EdgeS004G007082P06AtanValue
    q11EdgeS004G007082P06AtanMagnitude_exact q11EdgeS004G007082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P06AtanArgument = N3.frac (260576466941585888841) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (0 : Int) * 137399777870000000000 ≤ (260576466941585888841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 260576466941585888841 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G007082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082P06AtanPositive.lo = N3.frac (30060263764243337453448608816398271760147116766951852815594097986412463917669886458975297460029040557122794753632473549097821233304925149188119486271745359757459753350931) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30c275e7823881de
  have hBridge10 : q11EdgeS004G007082P06AtanPositive.hi = N3.frac (150301318821342612077062731234873231027130105700134763746924317270409450434445620440382698772745472189613336481291053446941279367266087880792705179030920977097890808851617) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef07d86d787da124
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1193579883373 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (30060263764243337453448608816398271760147116766951852815594097986412463917669886458975297460029040557122794753632473549097821233304925149188119486271745359757459753350931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15693400287025857170312980050887258404874964541568786949430224606766001844258670239859233931651425559618282817761915826639497916693596840448316568280097965689614375059456 rfl
  have hInt13 : (30060263764243337453448608816398271760147116766951852815594097986412463917669886458975297460029040557122794753632473549097821233304925149188119486271745359757459753350931 : Int) * 1099511627776 < ((1193579883373 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11997758053697120318934340016270043993637400423126573147150841287894895627768178716855929324962973621357845992057409481092283806771961965532599808910302034310385624940543 rfl
  have hBridge14 : (rdn q11EdgeS004G007082P06AtanPositive.lo) = N3.frac (1193579883373) 1099511627776 := root129_rdn_cert (1193579883373 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1193579883375 : Int)-1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) < (150301318821342612077062731234873231027130105700134763746924317270409450434445620440382698772745472189613336481291053446941279367266087880792705179030920977097890808851617 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 78467002353741848921550601004135707800052572365138962035549135491005484795448422173328589142653793071971711402888275554467622991649200839932296803278339736750676919713791 rfl
  have hInt17 : (150301318821342612077062731234873231027130105700134763746924317270409450434445620440382698772745472189613336481291053446941279367266087880792705179030920977097890808851617 : Int) * 1099511627776 ≤ (1193579883375 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 59988789349873038524685999331650804192509252458337838447356193982299002564685822610247227140418202832908932646208350984191285625678593189972285082673660263249323080286208 rfl
  have hBridge18 : (rup q11EdgeS004G007082P06AtanPositive.hi) = N3.frac (1193579883375) 1099511627776 := root129_rup_cert (1193579883375 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G007082P06AtanValue.lo = N3.frac (1193579883373) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G007082P06AtanValue.hi = N3.frac (1193579883375) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193579883373 : Int) * 1099511627776 = (1193579883373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G007082P06AtanPositive.lo) = q11EdgeS004G007082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1193579883375 : Int) * 1099511627776 = (1193579883375 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G007082P06AtanPositive.hi) = q11EdgeS004G007082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G007082P06 : EV := ⟨⟨((-166295221883 : Rat) / 1099511627776), ((-20786902735 : Rat) / 137438953472)⟩, ⟨((2586119945 : Rat) / 8589934592), ((331023352961 : Rat) / 1099511627776)⟩, ⟨((1193579883373 : Rat) / 1099511627776), ((1193579883375 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G007082P06AtU_exact : edge q11EdgeS004G007082P06U q11EdgeS004G007082Y = q11EdgeS004G007082P06 := by
  refine q11Edge082_exact q11EdgeS004G007082P06U q11EdgeS004G007082Y q11EdgeS004G007082P06LogArgument q11EdgeS004G007082P06AtanArgument q11EdgeS004G007082P06LogValue q11EdgeS004G007082P06AtanValue q11EdgeS004G007082P06
    q11EdgeS004G007082P06LogArgument_exact q11EdgeS004G007082P06AtanArgument_exact q11EdgeS004G007082P06LogValue_exact q11EdgeS004G007082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P06U = N3.frac (260576466941585888841) (217999941800047045000) := rfl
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
  have hInt18 : (0 : Int) * 217999941800047045000 ≤ (260576466941585888841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 260576466941585888841 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G007082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43599988360009409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43599988360009408 rfl
  have hInt22 : (0 : Int) * 43599988360009409 ≤ (27479955574000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27479955574000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G007082P06LogValue.lo = N3.frac (2586119945) (4294967296) := rfl
  have hBridge25 : q11EdgeS004G007082P06LogValue.hi = N3.frac (331023352961) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2586119945 : Int) * (8589934592 : Int) = (2586119945 : Int) * 2 * 4294967296 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P06LogValue.lo) = N3.frac (2586119945) (8589934592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (331023352961 : Int) * (1099511627776 : Int) = (331023352961 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P06LogValue.hi) = N3.frac (331023352961) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G007082P06AtanValue.lo = N3.frac (1193579883373) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G007082P06AtanValue.hi = N3.frac (1193579883375) (1099511627776) := rfl
  have hInt38 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2586119945 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (-6003814647 : Int) * 8589934592 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P06LogValue.lo) - (1 : Rat)) = N3.frac (-6003814647) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1872605241122210859072880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (260576466941585888841 : Int) * (-6003814647 : Int) * (1872605241122210859072880640000 : Int) = (-1564452808887404652832109654127 : Int) * 217999941800047045000 * 8589934592 := rfl
  have hBridge47 : (q11EdgeS004G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1564452808887404652832109654127) (1872605241122210859072880640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27479955574000000 : Int) * (1193579883373 : Int) * (374521048224442171814576128 : Int) = (256246266946172978680484375 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G007082Y * q11EdgeS004G007082P06AtanValue.lo) = N3.frac (256246266946172978680484375) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1872605241122210859072880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1872605241122210859072880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1564452808887404652832109654127 : Int) * 374521048224442171814576128 + (256246266946172978680484375 : Int) * 1872605241122210859072880640000) * (1872605241122210859072880640000 : Int) = (-283221474156539759429687779127 : Int) * 1872605241122210859072880640000 * 374521048224442171814576128 := rfl
  have hBridge57 : ((q11EdgeS004G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P06AtanValue.lo)) = N3.frac (-283221474156539759429687779127) (1872605241122210859072880640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((331023352961 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-768488274815 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P06LogValue.hi) - (1 : Rat)) = N3.frac (-768488274815) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (47938694172728597992265744384000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (260576466941585888841 : Int) * (-768488274815 : Int) * (47938694172728597992265744384000 : Int) = (-40049991907465443819113689967883 : Int) * 217999941800047045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P06LogValue.hi) - (1 : Rat))) = N3.frac (-40049991907465443819113689967883) (47938694172728597992265744384000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27479955574000000 : Int) * (1193579883375 : Int) * (374521048224442171814576128 : Int) = (256246266946602352986328125 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G007082Y * q11EdgeS004G007082P06AtanValue.hi) = N3.frac (256246266946602352986328125) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (47938694172728597992265744384000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (47938694172728597992265744384000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-40049991907465443819113689967883 : Int) * 374521048224442171814576128 + (256246266946602352986328125 : Int) * 47938694172728597992265744384000) * (47938694172728597992265744384000 : Int) = (-7250469738300342636863689967883 : Int) * 47938694172728597992265744384000 * 374521048224442171814576128 := rfl
  have hBridge77 : ((q11EdgeS004G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P06AtanValue.hi)) = N3.frac (-7250469738300342636863689967883) (47938694172728597992265744384000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1872605241122210859072880640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-166295221883 : Int) * 1872605241122210859072880640000 ≤ (-283221474156539759429687779127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 711423202837274249392918888448 rfl
  have hInt80 : (-283221474156539759429687779127 : Int) * 1099511627776 < ((-166295221883 : Int)+1) * 1872605241122210859072880640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1161182038284936609679961751551 rfl
  have hBridge81 : (rdn ((q11EdgeS004G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P06AtanValue.lo))) = N3.frac (-166295221883) 1099511627776 := root129_rdn_cert (-166295221883 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (47938694172728597992265744384000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-166295221880 : Int)-1) * 47938694172728597992265744384000 < (-7250469738300342636863689967883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40065478081351264236071175585791 rfl
  have hInt84 : (-7250469738300342636863689967883 : Int) * 1099511627776 ≤ (-166295221880 : Int) * 47938694172728597992265744384000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7873216091377333756194568798208 rfl
  have hBridge85 : (rup ((q11EdgeS004G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P06AtanValue.hi))) = N3.frac (-166295221880) 1099511627776 := root129_rup_cert (-166295221880 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G007082P06.g.lo = N3.frac (-166295221883) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-166295221883 : Int) * 1099511627776 = (-166295221883 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P06AtanValue.lo))) = q11EdgeS004G007082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G007082P06.g.hi = N3.frac (-20786902735) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-166295221880 : Int) * 137438953472 = (-20786902735 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P06AtanValue.hi))) = q11EdgeS004G007082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G007082P06.l.lo = N3.frac (2586119945) (8589934592) := rfl
  have hInt97 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2586119945 : Int) * 8589934592 = (2586119945 : Int) * 8589934592 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P06LogValue.lo) = q11EdgeS004G007082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G007082P06.l.hi = N3.frac (331023352961) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (331023352961 : Int) * 1099511627776 = (331023352961 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P06LogValue.hi) = q11EdgeS004G007082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G007082P06.a.lo = N3.frac (1193579883373) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1193579883373 : Int) * 1099511627776 = (1193579883373 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G007082P06AtanValue.lo = q11EdgeS004G007082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G007082P06.a.hi = N3.frac (1193579883375) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1193579883375 : Int) * 1099511627776 = (1193579883375 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G007082P06AtanValue.hi = q11EdgeS004G007082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G007082P06_exact : edge (q11EdgeS004G007082X - pinnedEdge 6) q11EdgeS004G007082Y = q11EdgeS004G007082P06 := by
  rw [q11EdgeS004G007082P06U_exact]
  exact q11EdgeS004G007082P06AtU_exact

end Li2Lean.P0.Q11Data
end
