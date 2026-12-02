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
def q11EdgeS004G007082F01U : Rat := ((805576321441703501341 : Rat) / 217999941800047045000)
def q11EdgeS004G007082F01LogArgument : Rat := ((667831908626272146098204676018898788798281 : Rat) / 47523974624823898854523964213232025000000)
def q11EdgeS004G007082F01AtanArgument : Rat := ((805576321441703501341 : Rat) / 137399777870000000000)
theorem q11EdgeS004G007082F01U_exact : q11EdgeS004G007082X + frequencyEdge 1 = q11EdgeS004G007082F01U := by
  have hBridge1 : q11EdgeS004G007082X = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478576408741632933841 : Int) * 2 + (3 : Int) * 217999941800047045000) * (217999941800047045000 : Int) = (805576321441703501341 : Int) * 217999941800047045000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G007082X + frequencyEdge 1) = N3.frac (805576321441703501341) (217999941800047045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G007082F01U = N3.frac (805576321441703501341) (217999941800047045000) := rfl
  have hInt9 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (805576321441703501341 : Int) * 217999941800047045000 = (805576321441703501341 : Int) * 217999941800047045000 := rfl
  have hBridge12 : (q11EdgeS004G007082X + frequencyEdge 1) = q11EdgeS004G007082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G007082F01LogArgument_exact : q11EdgeS004G007082F01U ^ 2 + q11EdgeS004G007082Y ^ 2 = q11EdgeS004G007082F01LogArgument := by
  have hBridge1 : q11EdgeS004G007082F01U = N3.frac (805576321441703501341) (217999941800047045000) := rfl
  have hInt2 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (805576321441703501341 : Int) * (805576321441703501341 : Int) * (47523974624823898854523964213232025000000 : Int) = (648953209667546804361304676018898788798281 : Int) * 217999941800047045000 * 217999941800047045000 := rfl
  have hBridge6 : (q11EdgeS004G007082F01U * q11EdgeS004G007082F01U) = N3.frac (648953209667546804361304676018898788798281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F01U ^ 2) = (q11EdgeS004G007082F01U * q11EdgeS004G007082F01U) := pow_two q11EdgeS004G007082F01U
  have hBridge8 : (q11EdgeS004G007082F01U ^ 2) = N3.frac (648953209667546804361304676018898788798281) (47523974624823898854523964213232025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((648953209667546804361304676018898788798281 : Int) * 1900958984992955954180958568529281 + (755147958349013669476000000000000 : Int) * 47523974624823898854523964213232025000000) * (47523974624823898854523964213232025000000 : Int) = (667831908626272146098204676018898788798281 : Int) * 47523974624823898854523964213232025000000 * 1900958984992955954180958568529281 := rfl
  have hBridge21 : ((q11EdgeS004G007082F01U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = N3.frac (667831908626272146098204676018898788798281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G007082F01LogArgument = N3.frac (667831908626272146098204676018898788798281) (47523974624823898854523964213232025000000) := rfl
  have hInt23 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (667831908626272146098204676018898788798281 : Int) * 47523974624823898854523964213232025000000 = (667831908626272146098204676018898788798281 : Int) * 47523974624823898854523964213232025000000 := rfl
  have hBridge26 : ((q11EdgeS004G007082F01U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = q11EdgeS004G007082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G007082F01AtanArgument_exact : q11EdgeS004G007082F01U / q11EdgeS004G007082Y = q11EdgeS004G007082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G007082F01U = N3.frac (805576321441703501341) (217999941800047045000) := rfl
  have hBridge2 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27479955574000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (805576321441703501341 : Int) * 43599988360009409 * (137399777870000000000 : Int) = (805576321441703501341 : Int) * 217999941800047045000 * (27479955574000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G007082F01U / q11EdgeS004G007082Y) = N3.frac (805576321441703501341) (137399777870000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G007082F01AtanArgument = N3.frac (805576321441703501341) (137399777870000000000) := rfl
  have hInt10 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (805576321441703501341 : Int) * 137399777870000000000 = (805576321441703501341 : Int) * 137399777870000000000 := rfl
  have hBridge13 : (q11EdgeS004G007082F01U / q11EdgeS004G007082Y) = q11EdgeS004G007082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G007082F01LogK : Int := 4
def q11EdgeS004G007082F01LogDown : Rat := ((482841130931 : Rat) / 549755813888)
def q11EdgeS004G007082F01LogUp : Rat := ((965682261863 : Rat) / 1099511627776)
def q11EdgeS004G007082F01LogY : Rat := ((-66914682957 : Rat) / 1032596944819)
theorem q11EdgeS004G007082F01LogK_exact : logRed q11EdgeS004G007082F01LogArgument = q11EdgeS004G007082F01LogK := by
  have hBridge1 : q11EdgeS004G007082F01LogArgument = N3.frac (667831908626272146098204676018898788798281) (47523974624823898854523964213232025000000) := rfl
  have hInt2 : (47523974624823898854523964213232025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2053314250207997112372250377557676631879 : Int) * 667831908626272146098204676018898788798281 + (28854252733517254660053933985459330979601 : Int) * 47523974624823898854523964213232025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G007082F01LogArgument.num = (667831908626272146098204676018898788798281 : Int) ∧ q11EdgeS004G007082F01LogArgument.den = (47523974624823898854523964213232025000000 : Nat) := N3.canonical hInt2 (-2053314250207997112372250377557676631879) (28854252733517254660053933985459330979601) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 667831908626272146098204676018898788798281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (667831908626272146098204676018898788798281 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 667831908626272146098204676018898788798281 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 47523974624823898854523964213232025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (47523974624823898854523964213232025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 47523974624823898854523964213232025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (380191796998591190836191713705856200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (667831908626272146098204676018898788798281 : Int) * 1 * (380191796998591190836191713705856200000000 : Int) = (667831908626272146098204676018898788798281 : Int) * 47523974624823898854523964213232025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G007082F01LogArgument / pow2z (3 : Int)) = N3.frac (667831908626272146098204676018898788798281) (380191796998591190836191713705856200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (380191796998591190836191713705856200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380191796998591190836191713705856199999999 rfl
  have hInt41 : (4 : Int) * 380191796998591190836191713705856200000000 < (667831908626272146098204676018898788798281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482728537884451674949847173233271566394842 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G007082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 135 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G007082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G007082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 667831908626272146098204676018898788798281 : Int) - (Nat.log2 47523974624823898854523964213232025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G007082F01LogArgument (3) he hBridge42
theorem q11EdgeS004G007082F01LogDown_exact : rdn (q11EdgeS004G007082F01LogArgument / pow2z q11EdgeS004G007082F01LogK) = q11EdgeS004G007082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G007082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G007082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F01LogArgument = N3.frac (667831908626272146098204676018898788798281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (760383593997182381672383427411712400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (667831908626272146098204676018898788798281 : Int) * 1 * (760383593997182381672383427411712400000000 : Int) = (667831908626272146098204676018898788798281 : Int) * 47523974624823898854523964213232025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F01LogArgument / pow2z q11EdgeS004G007082F01LogK) = N3.frac (667831908626272146098204676018898788798281) (760383593997182381672383427411712400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (760383593997182381672383427411712400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (965682261862 : Int) * 760383593997182381672383427411712400000000 ≤ (667831908626272146098204676018898788798281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 469615406882508037287795867960288420653056 rfl
  have hInt18 : (667831908626272146098204676018898788798281 : Int) * 1099511627776 < ((965682261862 : Int)+1) * 760383593997182381672383427411712400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290768187114674344384587559451423979346943 rfl
  have hBridge19 : (rdn (q11EdgeS004G007082F01LogArgument / pow2z q11EdgeS004G007082F01LogK)) = N3.frac (965682261862) 1099511627776 := root129_rdn_cert (965682261862 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082F01LogDown = N3.frac (482841130931) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (965682261862 : Int) * 549755813888 = (482841130931 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G007082F01LogArgument / pow2z q11EdgeS004G007082F01LogK)) = q11EdgeS004G007082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082F01LogUp_exact : rup (q11EdgeS004G007082F01LogArgument / pow2z q11EdgeS004G007082F01LogK) = q11EdgeS004G007082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G007082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G007082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F01LogArgument = N3.frac (667831908626272146098204676018898788798281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (760383593997182381672383427411712400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (667831908626272146098204676018898788798281 : Int) * 1 * (760383593997182381672383427411712400000000 : Int) = (667831908626272146098204676018898788798281 : Int) * 47523974624823898854523964213232025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F01LogArgument / pow2z q11EdgeS004G007082F01LogK) = N3.frac (667831908626272146098204676018898788798281) (760383593997182381672383427411712400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (760383593997182381672383427411712400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((965682261863 : Int)-1) * 760383593997182381672383427411712400000000 < (667831908626272146098204676018898788798281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 469615406882508037287795867960288420653055 rfl
  have hInt18 : (667831908626272146098204676018898788798281 : Int) * 1099511627776 ≤ (965682261863 : Int) * 760383593997182381672383427411712400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 290768187114674344384587559451423979346944 rfl
  have hBridge19 : (rup (q11EdgeS004G007082F01LogArgument / pow2z q11EdgeS004G007082F01LogK)) = N3.frac (965682261863) 1099511627776 := root129_rup_cert (965682261863 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082F01LogUp = N3.frac (965682261863) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (965682261863 : Int) * 1099511627776 = (965682261863 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G007082F01LogArgument / pow2z q11EdgeS004G007082F01LogK)) = q11EdgeS004G007082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082F01LogY_exact : logCoordinate q11EdgeS004G007082F01LogDown = q11EdgeS004G007082F01LogY := by
  have hBridge1 : q11EdgeS004G007082F01LogDown = N3.frac (482841130931) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((482841130931 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-66914682957 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G007082F01LogDown - (1 : Rat)) = N3.frac (-66914682957) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((482841130931 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1032596944819 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G007082F01LogDown + (1 : Rat)) = N3.frac (1032596944819) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-66914682957 : Int) * 549755813888 * (1032596944819 : Int) = (-66914682957 : Int) * 549755813888 * (1032596944819 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G007082F01LogDown - (1 : Rat)) / (q11EdgeS004G007082F01LogDown + (1 : Rat))) = N3.frac (-66914682957) (1032596944819) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G007082F01LogDown = ((q11EdgeS004G007082F01LogDown - (1 : Rat)) / (q11EdgeS004G007082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G007082F01LogDown = N3.frac (-66914682957) (1032596944819) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G007082F01LogY = N3.frac (-66914682957) (1032596944819) := rfl
  have hInt23 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-66914682957 : Int) * 1032596944819 = (-66914682957 : Int) * 1032596944819 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G007082F01LogDown = q11EdgeS004G007082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G007082F01LogH0 : Rat := ((531346853364683033592410570364872886939842041925866338536013551648859586393960611815986310592179156949169801582940328223852 : Rat) / 530602249700662655946533350851430240805277697971919726593016435355826969629974379691784170817839525590335230588829354173385)
def q11EdgeS004G007082F01LogH1 : Rat := ((498888593539057096764915201095949439556657946423379340675752244322126323125470581487031054125997249 : Rat) / 1492892960629577827795527076536072135644196510029123089907521658733349894611896833755297457683440355)
def q11EdgeS004G007082F01LogH2 : Rat := ((93622605989687188706441308236133626219711561339692559364917033898160527712 : Rat) / 466708535893710266945822156229954130724979805777303118886198407245882976185)
def q11EdgeS004G007082F01LogH3 : Rat := ((12546917641398812355335140513407215781324268745255 : Rat) / 87541516995643270129749167459154463019875889340317)
def q11EdgeS004G007082F01LogH4 : Rat := ((11769119128101984676745012 : Rat) / 105559388594503760163333339)
def q11EdgeS004G007082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082F01LogP1 : Rat := ((4477574795235826263849 : Rat) / 1066256450449532930942761)
def q11EdgeS004G007082F01LogP2 : Rat := ((20048676046931151495074218198630978164294801 : Rat) / 1136902818125237274412326850118889130128258303121)
def q11EdgeS004G007082F01LogP3 : Rat := ((89769446545587165401937598099735134739389516454298738411644949049 : Rat) / 1212229963360286407651486120077802936947999495525462646457658200638657081)
def q11EdgeS004G007082F01LogP4 : Rat := ((401949411234790903465850173888919275630320851465072638472815739585794032883537635629601 : Rat) / 1292548017861106344411711754576685831726577064960279731521663773795108133863114141779478318340641)
def q11EdgeS004G007082F01LogP5 : Rat := ((1799758552704779804361774886340474750020613189795206069772155606497075934718248825299958322255302908660594249 : Rat) / 1378187661560162742718268443769948677416305709017973315826016715209940180857076310887751093033349417117753845685271049801)
def q11EdgeS004G007082F01LogP6 : Rat := ((8058553533101031463349966067288966054422294133517849354128229117354660117866760414729305745231254136781746451521564401553806004401 : Rat) / 1469501484068481326363334168012270059006368048637814534147628154264990027371775463699719669053318650996376706884174497949605952623311267111440561)
theorem q11EdgeS004G007082F01LogH6_exact : hsum (q11EdgeS004G007082F01LogY ^ 2) 6 0 = q11EdgeS004G007082F01LogH6 := by
  have hBridge1 : q11EdgeS004G007082F01LogY = N3.frac (-66914682957) (1032596944819) := rfl
  have hInt2 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66914682957 : Int) * (-66914682957 : Int) * (1066256450449532930942761 : Int) = (4477574795235826263849 : Int) * 1032596944819 * 1032596944819 := rfl
  have hBridge6 : (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) = N3.frac (4477574795235826263849) (1066256450449532930942761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F01LogY ^ 2) = (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) := pow_two q11EdgeS004G007082F01LogY
  have hBridge8 : (q11EdgeS004G007082F01LogY ^ 2) = N3.frac (4477574795235826263849) (1066256450449532930942761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G007082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G007082F01LogH5_exact : hsum (q11EdgeS004G007082F01LogY ^ 2) 5 1 = q11EdgeS004G007082F01LogH5 := by
  have hBridge1 : q11EdgeS004G007082F01LogY = N3.frac (-66914682957) (1032596944819) := rfl
  have hInt2 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66914682957 : Int) * (-66914682957 : Int) * (1066256450449532930942761 : Int) = (4477574795235826263849 : Int) * 1032596944819 * 1032596944819 := rfl
  have hBridge6 : (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) = N3.frac (4477574795235826263849) (1066256450449532930942761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F01LogY ^ 2) = (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) := pow_two q11EdgeS004G007082F01LogY
  have hBridge8 : (q11EdgeS004G007082F01LogY ^ 2) = N3.frac (4477574795235826263849) (1066256450449532930942761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4477574795235826263849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1066256450449532930942761 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G007082F01LogY ^ 2) * q11EdgeS004G007082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082F01LogY ^ 2) * q11EdgeS004G007082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082F01LogY ^ 2) * q11EdgeS004G007082F01LogH6)) = q11EdgeS004G007082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F01LogY ^ 2) 5 0 q11EdgeS004G007082F01LogH6 q11EdgeS004G007082F01LogH5 q11EdgeS004G007082F01LogH6_exact hBridge32
theorem q11EdgeS004G007082F01LogH4_exact : hsum (q11EdgeS004G007082F01LogY ^ 2) 4 2 = q11EdgeS004G007082F01LogH4 := by
  have hBridge1 : q11EdgeS004G007082F01LogY = N3.frac (-66914682957) (1032596944819) := rfl
  have hInt2 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66914682957 : Int) * (-66914682957 : Int) * (1066256450449532930942761 : Int) = (4477574795235826263849 : Int) * 1032596944819 * 1032596944819 := rfl
  have hBridge6 : (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) = N3.frac (4477574795235826263849) (1066256450449532930942761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F01LogY ^ 2) = (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) := pow_two q11EdgeS004G007082F01LogY
  have hBridge8 : (q11EdgeS004G007082F01LogY ^ 2) = N3.frac (4477574795235826263849) (1066256450449532930942761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F01LogH4 = N3.frac (11769119128101984676745012) (105559388594503760163333339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11728820954944862240370371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4477574795235826263849 : Int) * (1 : Int) * (11728820954944862240370371 : Int) = (4477574795235826263849 : Int) * 1066256450449532930942761 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G007082F01LogY ^ 2) * q11EdgeS004G007082F01LogH5) = N3.frac (4477574795235826263849) (11728820954944862240370371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11728820954944862240370371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (105559388594503760163333339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11728820954944862240370371 + (4477574795235826263849 : Int) * 9) * (105559388594503760163333339 : Int) = (11769119128101984676745012 : Int) * 9 * 11728820954944862240370371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082F01LogY ^ 2) * q11EdgeS004G007082F01LogH5)) = N3.frac (11769119128101984676745012) (105559388594503760163333339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105559388594503760163333339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105559388594503760163333339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11769119128101984676745012 : Int) * 105559388594503760163333339 = (11769119128101984676745012 : Int) * 105559388594503760163333339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082F01LogY ^ 2) * q11EdgeS004G007082F01LogH5)) = q11EdgeS004G007082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F01LogY ^ 2) 4 1 q11EdgeS004G007082F01LogH5 q11EdgeS004G007082F01LogH4 q11EdgeS004G007082F01LogH5_exact hBridge32
theorem q11EdgeS004G007082F01LogH3_exact : hsum (q11EdgeS004G007082F01LogY ^ 2) 3 3 = q11EdgeS004G007082F01LogH3 := by
  have hBridge1 : q11EdgeS004G007082F01LogY = N3.frac (-66914682957) (1032596944819) := rfl
  have hInt2 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66914682957 : Int) * (-66914682957 : Int) * (1066256450449532930942761 : Int) = (4477574795235826263849 : Int) * 1032596944819 * 1032596944819 := rfl
  have hBridge6 : (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) = N3.frac (4477574795235826263849) (1066256450449532930942761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F01LogY ^ 2) = (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) := pow_two q11EdgeS004G007082F01LogY
  have hBridge8 : (q11EdgeS004G007082F01LogY ^ 2) = N3.frac (4477574795235826263849) (1066256450449532930942761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F01LogH3 = N3.frac (12546917641398812355335140513407215781324268745255) (87541516995643270129749167459154463019875889340317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F01LogH4 = N3.frac (11769119128101984676745012) (105559388594503760163333339) := rfl
  have hInt19 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (105559388594503760163333339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12505930999377610018535595351307780431410841334331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4477574795235826263849 : Int) * (11769119128101984676745012 : Int) * (12505930999377610018535595351307780431410841334331 : Int) = (5855234574457476685649308871347907130489630132 : Int) * 1066256450449532930942761 * 105559388594503760163333339 := rfl
  have hBridge23 : ((q11EdgeS004G007082F01LogY ^ 2) * q11EdgeS004G007082F01LogH4) = N3.frac (5855234574457476685649308871347907130489630132) (12505930999377610018535595351307780431410841334331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12505930999377610018535595351307780431410841334331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87541516995643270129749167459154463019875889340317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12505930999377610018535595351307780431410841334331 + (5855234574457476685649308871347907130489630132 : Int) * 7) * (87541516995643270129749167459154463019875889340317 : Int) = (12546917641398812355335140513407215781324268745255 : Int) * 7 * 12505930999377610018535595351307780431410841334331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082F01LogY ^ 2) * q11EdgeS004G007082F01LogH4)) = N3.frac (12546917641398812355335140513407215781324268745255) (87541516995643270129749167459154463019875889340317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87541516995643270129749167459154463019875889340317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87541516995643270129749167459154463019875889340317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12546917641398812355335140513407215781324268745255 : Int) * 87541516995643270129749167459154463019875889340317 = (12546917641398812355335140513407215781324268745255 : Int) * 87541516995643270129749167459154463019875889340317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082F01LogY ^ 2) * q11EdgeS004G007082F01LogH4)) = q11EdgeS004G007082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F01LogY ^ 2) 3 2 q11EdgeS004G007082F01LogH4 q11EdgeS004G007082F01LogH3 q11EdgeS004G007082F01LogH4_exact hBridge32
theorem q11EdgeS004G007082F01LogH2_exact : hsum (q11EdgeS004G007082F01LogY ^ 2) 2 4 = q11EdgeS004G007082F01LogH2 := by
  have hBridge1 : q11EdgeS004G007082F01LogY = N3.frac (-66914682957) (1032596944819) := rfl
  have hInt2 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66914682957 : Int) * (-66914682957 : Int) * (1066256450449532930942761 : Int) = (4477574795235826263849 : Int) * 1032596944819 * 1032596944819 := rfl
  have hBridge6 : (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) = N3.frac (4477574795235826263849) (1066256450449532930942761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F01LogY ^ 2) = (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) := pow_two q11EdgeS004G007082F01LogY
  have hBridge8 : (q11EdgeS004G007082F01LogY ^ 2) = N3.frac (4477574795235826263849) (1066256450449532930942761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F01LogH2 = N3.frac (93622605989687188706441308236133626219711561339692559364917033898160527712) (466708535893710266945822156229954130724979805777303118886198407245882976185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F01LogH3 = N3.frac (12546917641398812355335140513407215781324268745255) (87541516995643270129749167459154463019875889340317) := rfl
  have hInt19 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87541516995643270129749167459154463019875889340317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93341707178742053389164431245990826144995961155460623777239681449176595237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4477574795235826263849 : Int) * (12546917641398812355335140513407215781324268745255 : Int) * (93341707178742053389164431245990826144995961155460623777239681449176595237 : Int) = (56179762189027063455375398028560014943120036846387117535470489796786495 : Int) * 1066256450449532930942761 * 87541516995643270129749167459154463019875889340317 := rfl
  have hBridge23 : ((q11EdgeS004G007082F01LogY ^ 2) * q11EdgeS004G007082F01LogH3) = N3.frac (56179762189027063455375398028560014943120036846387117535470489796786495) (93341707178742053389164431245990826144995961155460623777239681449176595237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93341707178742053389164431245990826144995961155460623777239681449176595237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (466708535893710266945822156229954130724979805777303118886198407245882976185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 93341707178742053389164431245990826144995961155460623777239681449176595237 + (56179762189027063455375398028560014943120036846387117535470489796786495 : Int) * 5) * (466708535893710266945822156229954130724979805777303118886198407245882976185 : Int) = (93622605989687188706441308236133626219711561339692559364917033898160527712 : Int) * 5 * 93341707178742053389164431245990826144995961155460623777239681449176595237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082F01LogY ^ 2) * q11EdgeS004G007082F01LogH3)) = N3.frac (93622605989687188706441308236133626219711561339692559364917033898160527712) (466708535893710266945822156229954130724979805777303118886198407245882976185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (466708535893710266945822156229954130724979805777303118886198407245882976185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (466708535893710266945822156229954130724979805777303118886198407245882976185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93622605989687188706441308236133626219711561339692559364917033898160527712 : Int) * 466708535893710266945822156229954130724979805777303118886198407245882976185 = (93622605989687188706441308236133626219711561339692559364917033898160527712 : Int) * 466708535893710266945822156229954130724979805777303118886198407245882976185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082F01LogY ^ 2) * q11EdgeS004G007082F01LogH3)) = q11EdgeS004G007082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F01LogY ^ 2) 2 3 q11EdgeS004G007082F01LogH3 q11EdgeS004G007082F01LogH2 q11EdgeS004G007082F01LogH3_exact hBridge32
theorem q11EdgeS004G007082F01LogH1_exact : hsum (q11EdgeS004G007082F01LogY ^ 2) 1 5 = q11EdgeS004G007082F01LogH1 := by
  have hBridge1 : q11EdgeS004G007082F01LogY = N3.frac (-66914682957) (1032596944819) := rfl
  have hInt2 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66914682957 : Int) * (-66914682957 : Int) * (1066256450449532930942761 : Int) = (4477574795235826263849 : Int) * 1032596944819 * 1032596944819 := rfl
  have hBridge6 : (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) = N3.frac (4477574795235826263849) (1066256450449532930942761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F01LogY ^ 2) = (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) := pow_two q11EdgeS004G007082F01LogY
  have hBridge8 : (q11EdgeS004G007082F01LogY ^ 2) = N3.frac (4477574795235826263849) (1066256450449532930942761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F01LogH1 = N3.frac (498888593539057096764915201095949439556657946423379340675752244322126323125470581487031054125997249) (1492892960629577827795527076536072135644196510029123089907521658733349894611896833755297457683440355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F01LogH2 = N3.frac (93622605989687188706441308236133626219711561339692559364917033898160527712) (466708535893710266945822156229954130724979805777303118886198407245882976185) := rfl
  have hInt19 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (466708535893710266945822156229954130724979805777303118886198407245882976185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (497630986876525942598509025512024045214732170009707696635840552911116631537298944585099152561146785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4477574795235826263849 : Int) * (93622605989687188706441308236133626219711561339692559364917033898160527712 : Int) * (497630986876525942598509025512024045214732170009707696635840552911116631537298944585099152561146785 : Int) = (419202220843718055468725194641798113975258804557214679970563803669897196057212300643967188283488 : Int) * 1066256450449532930942761 * 466708535893710266945822156229954130724979805777303118886198407245882976185 := rfl
  have hBridge23 : ((q11EdgeS004G007082F01LogY ^ 2) * q11EdgeS004G007082F01LogH2) = N3.frac (419202220843718055468725194641798113975258804557214679970563803669897196057212300643967188283488) (497630986876525942598509025512024045214732170009707696635840552911116631537298944585099152561146785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (497630986876525942598509025512024045214732170009707696635840552911116631537298944585099152561146785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1492892960629577827795527076536072135644196510029123089907521658733349894611896833755297457683440355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 497630986876525942598509025512024045214732170009707696635840552911116631537298944585099152561146785 + (419202220843718055468725194641798113975258804557214679970563803669897196057212300643967188283488 : Int) * 3) * (1492892960629577827795527076536072135644196510029123089907521658733349894611896833755297457683440355 : Int) = (498888593539057096764915201095949439556657946423379340675752244322126323125470581487031054125997249 : Int) * 3 * 497630986876525942598509025512024045214732170009707696635840552911116631537298944585099152561146785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082F01LogY ^ 2) * q11EdgeS004G007082F01LogH2)) = N3.frac (498888593539057096764915201095949439556657946423379340675752244322126323125470581487031054125997249) (1492892960629577827795527076536072135644196510029123089907521658733349894611896833755297457683440355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1492892960629577827795527076536072135644196510029123089907521658733349894611896833755297457683440355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1492892960629577827795527076536072135644196510029123089907521658733349894611896833755297457683440355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (498888593539057096764915201095949439556657946423379340675752244322126323125470581487031054125997249 : Int) * 1492892960629577827795527076536072135644196510029123089907521658733349894611896833755297457683440355 = (498888593539057096764915201095949439556657946423379340675752244322126323125470581487031054125997249 : Int) * 1492892960629577827795527076536072135644196510029123089907521658733349894611896833755297457683440355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082F01LogY ^ 2) * q11EdgeS004G007082F01LogH2)) = q11EdgeS004G007082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F01LogY ^ 2) 1 4 q11EdgeS004G007082F01LogH2 q11EdgeS004G007082F01LogH1 q11EdgeS004G007082F01LogH2_exact hBridge32
theorem q11EdgeS004G007082F01LogH0_exact : hsum (q11EdgeS004G007082F01LogY ^ 2) 0 6 = q11EdgeS004G007082F01LogH0 := by
  have hBridge1 : q11EdgeS004G007082F01LogY = N3.frac (-66914682957) (1032596944819) := rfl
  have hInt2 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66914682957 : Int) * (-66914682957 : Int) * (1066256450449532930942761 : Int) = (4477574795235826263849 : Int) * 1032596944819 * 1032596944819 := rfl
  have hBridge6 : (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) = N3.frac (4477574795235826263849) (1066256450449532930942761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F01LogY ^ 2) = (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) := pow_two q11EdgeS004G007082F01LogY
  have hBridge8 : (q11EdgeS004G007082F01LogY ^ 2) = N3.frac (4477574795235826263849) (1066256450449532930942761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F01LogH0 = N3.frac (531346853364683033592410570364872886939842041925866338536013551648859586393960611815986310592179156949169801582940328223852) (530602249700662655946533350851430240805277697971919726593016435355826969629974379691784170817839525590335230588829354173385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F01LogH1 = N3.frac (498888593539057096764915201095949439556657946423379340675752244322126323125470581487031054125997249) (1492892960629577827795527076536072135644196510029123089907521658733349894611896833755297457683440355) := rfl
  have hInt19 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1492892960629577827795527076536072135644196510029123089907521658733349894611896833755297457683440355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (530602249700662655946533350851430240805277697971919726593016435355826969629974379691784170817839525590335230588829354173385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4477574795235826263849 : Int) * (498888593539057096764915201095949439556657946423379340675752244322126323125470581487031054125997249 : Int) * (530602249700662655946533350851430240805277697971919726593016435355826969629974379691784170817839525590335230588829354173385 : Int) = (744603664020377645877219513442646134564343953946611942997116293032616763986232124202139774339631358834570994110974050467 : Int) * 1066256450449532930942761 * 1492892960629577827795527076536072135644196510029123089907521658733349894611896833755297457683440355 := rfl
  have hBridge23 : ((q11EdgeS004G007082F01LogY ^ 2) * q11EdgeS004G007082F01LogH1) = N3.frac (744603664020377645877219513442646134564343953946611942997116293032616763986232124202139774339631358834570994110974050467) (530602249700662655946533350851430240805277697971919726593016435355826969629974379691784170817839525590335230588829354173385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (530602249700662655946533350851430240805277697971919726593016435355826969629974379691784170817839525590335230588829354173385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (530602249700662655946533350851430240805277697971919726593016435355826969629974379691784170817839525590335230588829354173385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 530602249700662655946533350851430240805277697971919726593016435355826969629974379691784170817839525590335230588829354173385 + (744603664020377645877219513442646134564343953946611942997116293032616763986232124202139774339631358834570994110974050467 : Int) * 1) * (530602249700662655946533350851430240805277697971919726593016435355826969629974379691784170817839525590335230588829354173385 : Int) = (531346853364683033592410570364872886939842041925866338536013551648859586393960611815986310592179156949169801582940328223852 : Int) * 1 * 530602249700662655946533350851430240805277697971919726593016435355826969629974379691784170817839525590335230588829354173385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082F01LogY ^ 2) * q11EdgeS004G007082F01LogH1)) = N3.frac (531346853364683033592410570364872886939842041925866338536013551648859586393960611815986310592179156949169801582940328223852) (530602249700662655946533350851430240805277697971919726593016435355826969629974379691784170817839525590335230588829354173385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (530602249700662655946533350851430240805277697971919726593016435355826969629974379691784170817839525590335230588829354173385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (530602249700662655946533350851430240805277697971919726593016435355826969629974379691784170817839525590335230588829354173385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (531346853364683033592410570364872886939842041925866338536013551648859586393960611815986310592179156949169801582940328223852 : Int) * 530602249700662655946533350851430240805277697971919726593016435355826969629974379691784170817839525590335230588829354173385 = (531346853364683033592410570364872886939842041925866338536013551648859586393960611815986310592179156949169801582940328223852 : Int) * 530602249700662655946533350851430240805277697971919726593016435355826969629974379691784170817839525590335230588829354173385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082F01LogY ^ 2) * q11EdgeS004G007082F01LogH1)) = q11EdgeS004G007082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F01LogY ^ 2) 0 5 q11EdgeS004G007082F01LogH1 q11EdgeS004G007082F01LogH0 q11EdgeS004G007082F01LogH1_exact hBridge32
theorem q11EdgeS004G007082F01LogP0_exact : (q11EdgeS004G007082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G007082F01LogP0 := by
  have hBridge1 : q11EdgeS004G007082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G007082F01LogP1_exact : (q11EdgeS004G007082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G007082F01LogP1 := by
  have hBridge1 : q11EdgeS004G007082F01LogP1 = N3.frac (4477574795235826263849) (1066256450449532930942761) := rfl
  have hBridge2 : q11EdgeS004G007082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082F01LogY = N3.frac (-66914682957) (1032596944819) := rfl
  have hInt4 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66914682957 : Int) * (-66914682957 : Int) * (1066256450449532930942761 : Int) = (4477574795235826263849 : Int) * 1032596944819 * 1032596944819 := rfl
  have hBridge8 : (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) = N3.frac (4477574795235826263849) (1066256450449532930942761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F01LogY ^ 2) = (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) := pow_two q11EdgeS004G007082F01LogY
  have hBridge10 : (q11EdgeS004G007082F01LogY ^ 2) = N3.frac (4477574795235826263849) (1066256450449532930942761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4477574795235826263849 : Int) * (1066256450449532930942761 : Int) = (4477574795235826263849 : Int) * 1 * 1066256450449532930942761 := rfl
  have hBridge15 : (q11EdgeS004G007082F01LogP0 * (q11EdgeS004G007082F01LogY ^ 2)) = N3.frac (4477574795235826263849) (1066256450449532930942761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4477574795235826263849 : Int) * 1066256450449532930942761 = (4477574795235826263849 : Int) * 1066256450449532930942761 := rfl
  have hBridge19 : (q11EdgeS004G007082F01LogP0 * (q11EdgeS004G007082F01LogY ^ 2)) = q11EdgeS004G007082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F01LogY ^ 2) 0 q11EdgeS004G007082F01LogP0 q11EdgeS004G007082F01LogP1 q11EdgeS004G007082F01LogP0_exact hBridge19
theorem q11EdgeS004G007082F01LogP2_exact : (q11EdgeS004G007082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G007082F01LogP2 := by
  have hBridge1 : q11EdgeS004G007082F01LogP2 = N3.frac (20048676046931151495074218198630978164294801) (1136902818125237274412326850118889130128258303121) := rfl
  have hBridge2 : q11EdgeS004G007082F01LogP1 = N3.frac (4477574795235826263849) (1066256450449532930942761) := rfl
  have hBridge3 : q11EdgeS004G007082F01LogY = N3.frac (-66914682957) (1032596944819) := rfl
  have hInt4 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66914682957 : Int) * (-66914682957 : Int) * (1066256450449532930942761 : Int) = (4477574795235826263849 : Int) * 1032596944819 * 1032596944819 := rfl
  have hBridge8 : (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) = N3.frac (4477574795235826263849) (1066256450449532930942761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F01LogY ^ 2) = (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) := pow_two q11EdgeS004G007082F01LogY
  have hBridge10 : (q11EdgeS004G007082F01LogY ^ 2) = N3.frac (4477574795235826263849) (1066256450449532930942761) := hBridge9.trans hBridge8
  have hInt11 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1136902818125237274412326850118889130128258303121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4477574795235826263849 : Int) * (4477574795235826263849 : Int) * (1136902818125237274412326850118889130128258303121 : Int) = (20048676046931151495074218198630978164294801 : Int) * 1066256450449532930942761 * 1066256450449532930942761 := rfl
  have hBridge15 : (q11EdgeS004G007082F01LogP1 * (q11EdgeS004G007082F01LogY ^ 2)) = N3.frac (20048676046931151495074218198630978164294801) (1136902818125237274412326850118889130128258303121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1136902818125237274412326850118889130128258303121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1136902818125237274412326850118889130128258303121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20048676046931151495074218198630978164294801 : Int) * 1136902818125237274412326850118889130128258303121 = (20048676046931151495074218198630978164294801 : Int) * 1136902818125237274412326850118889130128258303121 := rfl
  have hBridge19 : (q11EdgeS004G007082F01LogP1 * (q11EdgeS004G007082F01LogY ^ 2)) = q11EdgeS004G007082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F01LogY ^ 2) 1 q11EdgeS004G007082F01LogP1 q11EdgeS004G007082F01LogP2 q11EdgeS004G007082F01LogP1_exact hBridge19
theorem q11EdgeS004G007082F01LogP3_exact : (q11EdgeS004G007082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G007082F01LogP3 := by
  have hBridge1 : q11EdgeS004G007082F01LogP3 = N3.frac (89769446545587165401937598099735134739389516454298738411644949049) (1212229963360286407651486120077802936947999495525462646457658200638657081) := rfl
  have hBridge2 : q11EdgeS004G007082F01LogP2 = N3.frac (20048676046931151495074218198630978164294801) (1136902818125237274412326850118889130128258303121) := rfl
  have hBridge3 : q11EdgeS004G007082F01LogY = N3.frac (-66914682957) (1032596944819) := rfl
  have hInt4 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66914682957 : Int) * (-66914682957 : Int) * (1066256450449532930942761 : Int) = (4477574795235826263849 : Int) * 1032596944819 * 1032596944819 := rfl
  have hBridge8 : (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) = N3.frac (4477574795235826263849) (1066256450449532930942761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F01LogY ^ 2) = (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) := pow_two q11EdgeS004G007082F01LogY
  have hBridge10 : (q11EdgeS004G007082F01LogY ^ 2) = N3.frac (4477574795235826263849) (1066256450449532930942761) := hBridge9.trans hBridge8
  have hInt11 : (1136902818125237274412326850118889130128258303121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1212229963360286407651486120077802936947999495525462646457658200638657081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20048676046931151495074218198630978164294801 : Int) * (4477574795235826263849 : Int) * (1212229963360286407651486120077802936947999495525462646457658200638657081 : Int) = (89769446545587165401937598099735134739389516454298738411644949049 : Int) * 1136902818125237274412326850118889130128258303121 * 1066256450449532930942761 := rfl
  have hBridge15 : (q11EdgeS004G007082F01LogP2 * (q11EdgeS004G007082F01LogY ^ 2)) = N3.frac (89769446545587165401937598099735134739389516454298738411644949049) (1212229963360286407651486120077802936947999495525462646457658200638657081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1212229963360286407651486120077802936947999495525462646457658200638657081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1212229963360286407651486120077802936947999495525462646457658200638657081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89769446545587165401937598099735134739389516454298738411644949049 : Int) * 1212229963360286407651486120077802936947999495525462646457658200638657081 = (89769446545587165401937598099735134739389516454298738411644949049 : Int) * 1212229963360286407651486120077802936947999495525462646457658200638657081 := rfl
  have hBridge19 : (q11EdgeS004G007082F01LogP2 * (q11EdgeS004G007082F01LogY ^ 2)) = q11EdgeS004G007082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F01LogY ^ 2) 2 q11EdgeS004G007082F01LogP2 q11EdgeS004G007082F01LogP3 q11EdgeS004G007082F01LogP2_exact hBridge19
theorem q11EdgeS004G007082F01LogP4_exact : (q11EdgeS004G007082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G007082F01LogP4 := by
  have hBridge1 : q11EdgeS004G007082F01LogP4 = N3.frac (401949411234790903465850173888919275630320851465072638472815739585794032883537635629601) (1292548017861106344411711754576685831726577064960279731521663773795108133863114141779478318340641) := rfl
  have hBridge2 : q11EdgeS004G007082F01LogP3 = N3.frac (89769446545587165401937598099735134739389516454298738411644949049) (1212229963360286407651486120077802936947999495525462646457658200638657081) := rfl
  have hBridge3 : q11EdgeS004G007082F01LogY = N3.frac (-66914682957) (1032596944819) := rfl
  have hInt4 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66914682957 : Int) * (-66914682957 : Int) * (1066256450449532930942761 : Int) = (4477574795235826263849 : Int) * 1032596944819 * 1032596944819 := rfl
  have hBridge8 : (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) = N3.frac (4477574795235826263849) (1066256450449532930942761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F01LogY ^ 2) = (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) := pow_two q11EdgeS004G007082F01LogY
  have hBridge10 : (q11EdgeS004G007082F01LogY ^ 2) = N3.frac (4477574795235826263849) (1066256450449532930942761) := hBridge9.trans hBridge8
  have hInt11 : (1212229963360286407651486120077802936947999495525462646457658200638657081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1292548017861106344411711754576685831726577064960279731521663773795108133863114141779478318340641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89769446545587165401937598099735134739389516454298738411644949049 : Int) * (4477574795235826263849 : Int) * (1292548017861106344411711754576685831726577064960279731521663773795108133863114141779478318340641 : Int) = (401949411234790903465850173888919275630320851465072638472815739585794032883537635629601 : Int) * 1212229963360286407651486120077802936947999495525462646457658200638657081 * 1066256450449532930942761 := rfl
  have hBridge15 : (q11EdgeS004G007082F01LogP3 * (q11EdgeS004G007082F01LogY ^ 2)) = N3.frac (401949411234790903465850173888919275630320851465072638472815739585794032883537635629601) (1292548017861106344411711754576685831726577064960279731521663773795108133863114141779478318340641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1292548017861106344411711754576685831726577064960279731521663773795108133863114141779478318340641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1292548017861106344411711754576685831726577064960279731521663773795108133863114141779478318340641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (401949411234790903465850173888919275630320851465072638472815739585794032883537635629601 : Int) * 1292548017861106344411711754576685831726577064960279731521663773795108133863114141779478318340641 = (401949411234790903465850173888919275630320851465072638472815739585794032883537635629601 : Int) * 1292548017861106344411711754576685831726577064960279731521663773795108133863114141779478318340641 := rfl
  have hBridge19 : (q11EdgeS004G007082F01LogP3 * (q11EdgeS004G007082F01LogY ^ 2)) = q11EdgeS004G007082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F01LogY ^ 2) 3 q11EdgeS004G007082F01LogP3 q11EdgeS004G007082F01LogP4 q11EdgeS004G007082F01LogP3_exact hBridge19
theorem q11EdgeS004G007082F01LogP5_exact : (q11EdgeS004G007082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G007082F01LogP5 := by
  have hBridge1 : q11EdgeS004G007082F01LogP5 = N3.frac (1799758552704779804361774886340474750020613189795206069772155606497075934718248825299958322255302908660594249) (1378187661560162742718268443769948677416305709017973315826016715209940180857076310887751093033349417117753845685271049801) := rfl
  have hBridge2 : q11EdgeS004G007082F01LogP4 = N3.frac (401949411234790903465850173888919275630320851465072638472815739585794032883537635629601) (1292548017861106344411711754576685831726577064960279731521663773795108133863114141779478318340641) := rfl
  have hBridge3 : q11EdgeS004G007082F01LogY = N3.frac (-66914682957) (1032596944819) := rfl
  have hInt4 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66914682957 : Int) * (-66914682957 : Int) * (1066256450449532930942761 : Int) = (4477574795235826263849 : Int) * 1032596944819 * 1032596944819 := rfl
  have hBridge8 : (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) = N3.frac (4477574795235826263849) (1066256450449532930942761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F01LogY ^ 2) = (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) := pow_two q11EdgeS004G007082F01LogY
  have hBridge10 : (q11EdgeS004G007082F01LogY ^ 2) = N3.frac (4477574795235826263849) (1066256450449532930942761) := hBridge9.trans hBridge8
  have hInt11 : (1292548017861106344411711754576685831726577064960279731521663773795108133863114141779478318340641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1378187661560162742718268443769948677416305709017973315826016715209940180857076310887751093033349417117753845685271049801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (401949411234790903465850173888919275630320851465072638472815739585794032883537635629601 : Int) * (4477574795235826263849 : Int) * (1378187661560162742718268443769948677416305709017973315826016715209940180857076310887751093033349417117753845685271049801 : Int) = (1799758552704779804361774886340474750020613189795206069772155606497075934718248825299958322255302908660594249 : Int) * 1292548017861106344411711754576685831726577064960279731521663773795108133863114141779478318340641 * 1066256450449532930942761 := rfl
  have hBridge15 : (q11EdgeS004G007082F01LogP4 * (q11EdgeS004G007082F01LogY ^ 2)) = N3.frac (1799758552704779804361774886340474750020613189795206069772155606497075934718248825299958322255302908660594249) (1378187661560162742718268443769948677416305709017973315826016715209940180857076310887751093033349417117753845685271049801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1378187661560162742718268443769948677416305709017973315826016715209940180857076310887751093033349417117753845685271049801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1378187661560162742718268443769948677416305709017973315826016715209940180857076310887751093033349417117753845685271049801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1799758552704779804361774886340474750020613189795206069772155606497075934718248825299958322255302908660594249 : Int) * 1378187661560162742718268443769948677416305709017973315826016715209940180857076310887751093033349417117753845685271049801 = (1799758552704779804361774886340474750020613189795206069772155606497075934718248825299958322255302908660594249 : Int) * 1378187661560162742718268443769948677416305709017973315826016715209940180857076310887751093033349417117753845685271049801 := rfl
  have hBridge19 : (q11EdgeS004G007082F01LogP4 * (q11EdgeS004G007082F01LogY ^ 2)) = q11EdgeS004G007082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F01LogY ^ 2) 4 q11EdgeS004G007082F01LogP4 q11EdgeS004G007082F01LogP5 q11EdgeS004G007082F01LogP4_exact hBridge19
theorem q11EdgeS004G007082F01LogP6_exact : (q11EdgeS004G007082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G007082F01LogP6 := by
  have hBridge1 : q11EdgeS004G007082F01LogP6 = N3.frac (8058553533101031463349966067288966054422294133517849354128229117354660117866760414729305745231254136781746451521564401553806004401) (1469501484068481326363334168012270059006368048637814534147628154264990027371775463699719669053318650996376706884174497949605952623311267111440561) := rfl
  have hBridge2 : q11EdgeS004G007082F01LogP5 = N3.frac (1799758552704779804361774886340474750020613189795206069772155606497075934718248825299958322255302908660594249) (1378187661560162742718268443769948677416305709017973315826016715209940180857076310887751093033349417117753845685271049801) := rfl
  have hBridge3 : q11EdgeS004G007082F01LogY = N3.frac (-66914682957) (1032596944819) := rfl
  have hInt4 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66914682957 : Int) * (-66914682957 : Int) * (1066256450449532930942761 : Int) = (4477574795235826263849 : Int) * 1032596944819 * 1032596944819 := rfl
  have hBridge8 : (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) = N3.frac (4477574795235826263849) (1066256450449532930942761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F01LogY ^ 2) = (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) := pow_two q11EdgeS004G007082F01LogY
  have hBridge10 : (q11EdgeS004G007082F01LogY ^ 2) = N3.frac (4477574795235826263849) (1066256450449532930942761) := hBridge9.trans hBridge8
  have hInt11 : (1378187661560162742718268443769948677416305709017973315826016715209940180857076310887751093033349417117753845685271049801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1469501484068481326363334168012270059006368048637814534147628154264990027371775463699719669053318650996376706884174497949605952623311267111440561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1799758552704779804361774886340474750020613189795206069772155606497075934718248825299958322255302908660594249 : Int) * (4477574795235826263849 : Int) * (1469501484068481326363334168012270059006368048637814534147628154264990027371775463699719669053318650996376706884174497949605952623311267111440561 : Int) = (8058553533101031463349966067288966054422294133517849354128229117354660117866760414729305745231254136781746451521564401553806004401 : Int) * 1378187661560162742718268443769948677416305709017973315826016715209940180857076310887751093033349417117753845685271049801 * 1066256450449532930942761 := rfl
  have hBridge15 : (q11EdgeS004G007082F01LogP5 * (q11EdgeS004G007082F01LogY ^ 2)) = N3.frac (8058553533101031463349966067288966054422294133517849354128229117354660117866760414729305745231254136781746451521564401553806004401) (1469501484068481326363334168012270059006368048637814534147628154264990027371775463699719669053318650996376706884174497949605952623311267111440561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1469501484068481326363334168012270059006368048637814534147628154264990027371775463699719669053318650996376706884174497949605952623311267111440561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1469501484068481326363334168012270059006368048637814534147628154264990027371775463699719669053318650996376706884174497949605952623311267111440561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8058553533101031463349966067288966054422294133517849354128229117354660117866760414729305745231254136781746451521564401553806004401 : Int) * 1469501484068481326363334168012270059006368048637814534147628154264990027371775463699719669053318650996376706884174497949605952623311267111440561 = (8058553533101031463349966067288966054422294133517849354128229117354660117866760414729305745231254136781746451521564401553806004401 : Int) * 1469501484068481326363334168012270059006368048637814534147628154264990027371775463699719669053318650996376706884174497949605952623311267111440561 := rfl
  have hBridge19 : (q11EdgeS004G007082F01LogP5 * (q11EdgeS004G007082F01LogY ^ 2)) = q11EdgeS004G007082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F01LogY ^ 2) 5 q11EdgeS004G007082F01LogP5 q11EdgeS004G007082F01LogP6 q11EdgeS004G007082F01LogP5_exact hBridge19
def q11EdgeS004G007082F01LogPositive : QI := ⟨((2905791743783 : Rat) / 1099511627776), ((2905791743785 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G007082F01LogPositive_exact : logPos q11EdgeS004G007082F01LogArgument q11EdgeS004G007082F01LogK = q11EdgeS004G007082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G007082F01LogArgument q11EdgeS004G007082F01LogK q11EdgeS004G007082F01LogDown q11EdgeS004G007082F01LogUp q11EdgeS004G007082F01LogY q11EdgeS004G007082F01LogH0 q11EdgeS004G007082F01LogP6 q11EdgeS004G007082F01LogPositive
    q11EdgeS004G007082F01LogDown_exact q11EdgeS004G007082F01LogUp_exact q11EdgeS004G007082F01LogY_exact q11EdgeS004G007082F01LogH0_exact q11EdgeS004G007082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F01LogDown = N3.frac (482841130931) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G007082F01LogUp = N3.frac (965682261863) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082F01LogY = N3.frac (-66914682957) (1032596944819) := rfl
  have hBridge7 : q11EdgeS004G007082F01LogH0 = N3.frac (531346853364683033592410570364872886939842041925866338536013551648859586393960611815986310592179156949169801582940328223852) (530602249700662655946533350851430240805277697971919726593016435355826969629974379691784170817839525590335230588829354173385) := rfl
  have hBridge8 : q11EdgeS004G007082F01LogP6 = N3.frac (8058553533101031463349966067288966054422294133517849354128229117354660117866760414729305745231254136781746451521564401553806004401) (1469501484068481326363334168012270059006368048637814534147628154264990027371775463699719669053318650996376706884174497949605952623311267111440561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (482841130931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482841130930 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G007082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1032596944819 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1032596944818 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-66914682957 : Int) * 1 < (0 : Int) * 1032596944819 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66914682956 rfl
  have hBridge16 : q11EdgeS004G007082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G007082F01LogY) = N3.frac (66914682957) (1032596944819) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-66914682957) (1032596944819))
  have hInt18 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (530602249700662655946533350851430240805277697971919726593016435355826969629974379691784170817839525590335230588829354173385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (547898261954992415810156480703477479032035217216681742132266558969880941989114643394981013661646310706800526500045065509182238203442315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-66914682957 : Int) * (531346853364683033592410570364872886939842041925866338536013551648859586393960611815986310592179156949169801582940328223852 : Int) * (547898261954992415810156480703477479032035217216681742132266558969880941989114643394981013661646310706800526500045065509182238203442315 : Int) = (-35554906233097333893633134077341009039184836167128847740695778335238983814162025239212471997527799210997240637281048802948575505290364 : Int) * 1032596944819 * 530602249700662655946533350851430240805277697971919726593016435355826969629974379691784170817839525590335230588829354173385 := rfl
  have hBridge22 : (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogH0) = N3.frac (-35554906233097333893633134077341009039184836167128847740695778335238983814162025239212471997527799210997240637281048802948575505290364) (547898261954992415810156480703477479032035217216681742132266558969880941989114643394981013661646310706800526500045065509182238203442315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (547898261954992415810156480703477479032035217216681742132266558969880941989114643394981013661646310706800526500045065509182238203442315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (547898261954992415810156480703477479032035217216681742132266558969880941989114643394981013661646310706800526500045065509182238203442315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-35554906233097333893633134077341009039184836167128847740695778335238983814162025239212471997527799210997240637281048802948575505290364 : Int) * (547898261954992415810156480703477479032035217216681742132266558969880941989114643394981013661646310706800526500045065509182238203442315 : Int) = (-71109812466194667787266268154682018078369672334257695481391556670477967628324050478424943995055598421994481274562097605897151010580728 : Int) * 1 * 547898261954992415810156480703477479032035217216681742132266558969880941989114643394981013661646310706800526500045065509182238203442315 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogH0)) = N3.frac (-71109812466194667787266268154682018078369672334257695481391556670477967628324050478424943995055598421994481274562097605897151010580728) (547898261954992415810156480703477479032035217216681742132266558969880941989114643394981013661646310706800526500045065509182238203442315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1469501484068481326363334168012270059006368048637814534147628154264990027371775463699719669053318650996376706884174497949605952623311267111440561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1517402742856100219775931701831823301034724501888866082633994580409296726797598528087997568691218621031729117767414871483636286503767272778533158490515403459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66914682957 : Int) * (8058553533101031463349966067288966054422294133517849354128229117354660117866760414729305745231254136781746451521564401553806004401 : Int) * (1517402742856100219775931701831823301034724501888866082633994580409296726797598528087997568691218621031729117767414871483636286503767272778533158490515403459 : Int) = (539235554759467725419744744529349292036003019736947916631977670511643028313546524320289326918867985210245276108325252178630366961175861693757 : Int) * 1032596944819 * 1469501484068481326363334168012270059006368048637814534147628154264990027371775463699719669053318650996376706884174497949605952623311267111440561 := rfl
  have hBridge32 : ((-q11EdgeS004G007082F01LogY) * q11EdgeS004G007082F01LogP6) = N3.frac (539235554759467725419744744529349292036003019736947916631977670511643028313546524320289326918867985210245276108325252178630366961175861693757) (1517402742856100219775931701831823301034724501888866082633994580409296726797598528087997568691218621031729117767414871483636286503767272778533158490515403459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1032596944819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-66914682957 : Int) * (-66914682957 : Int) * (1066256450449532930942761 : Int) = (4477574795235826263849 : Int) * 1032596944819 * 1032596944819 := rfl
  have hBridge37 : (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) = N3.frac (4477574795235826263849) (1066256450449532930942761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G007082F01LogY ^ 2) = (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogY) := pow_two q11EdgeS004G007082F01LogY
  have hBridge39 : (q11EdgeS004G007082F01LogY ^ 2) = N3.frac (4477574795235826263849) (1066256450449532930942761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1066256450449532930942761 - (4477574795235826263849 : Int) * 1) * (1066256450449532930942761 : Int) = (1061778875654297104678912 : Int) * 1 * 1066256450449532930942761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G007082F01LogY ^ 2)) = N3.frac (1061778875654297104678912) (1066256450449532930942761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1517402742856100219775931701831823301034724501888866082633994580409296726797598528087997568691218621031729117767414871483636286503767272778533158490515403459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1066256450449532930942761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1511030650783156868436882551901907886722318430607661401272002560885688246425148275224879589914454692416987233224480350116547845010337199293028639581119971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1061778875654297104678912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (539235554759467725419744744529349292036003019736947916631977670511643028313546524320289326918867985210245276108325252178630366961175861693757 : Int) * 1066256450449532930942761 * (1511030650783156868436882551901907886722318430607661401272002560885688246425148275224879589914454692416987233224480350116547845010337199293028639581119971328 : Int) = (539235554759467725419744744529349292036003019736947916631977670511643028313546524320289326918867985210245276108325252178630366961175861693757 : Int) * 1517402742856100219775931701831823301034724501888866082633994580409296726797598528087997568691218621031729117767414871483636286503767272778533158490515403459 * (1061778875654297104678912 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G007082F01LogY) * q11EdgeS004G007082F01LogP6) / ((1 : Rat) - (q11EdgeS004G007082F01LogY ^ 2))) = N3.frac (539235554759467725419744744529349292036003019736947916631977670511643028313546524320289326918867985210245276108325252178630366961175861693757) (1511030650783156868436882551901907886722318430607661401272002560885688246425148275224879589914454692416987233224480350116547845010337199293028639581119971328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1511030650783156868436882551901907886722318430607661401272002560885688246425148275224879589914454692416987233224480350116547845010337199293028639581119971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (755515325391578434218441275950953943361159215303830700636001280442844123212574137612439794957227346208493616612240175058273922505168599646514319790559985664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (539235554759467725419744744529349292036003019736947916631977670511643028313546524320289326918867985210245276108325252178630366961175861693757 : Int) * (755515325391578434218441275950953943361159215303830700636001280442844123212574137612439794957227346208493616612240175058273922505168599646514319790559985664 : Int) = (539235554759467725419744744529349292036003019736947916631977670511643028313546524320289326918867985210245276108325252178630366961175861693757 : Int) * 1 * 1511030650783156868436882551901907886722318430607661401272002560885688246425148275224879589914454692416987233224480350116547845010337199293028639581119971328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G007082F01LogY) * q11EdgeS004G007082F01LogP6) / ((1 : Rat) - (q11EdgeS004G007082F01LogY ^ 2)))) = N3.frac (539235554759467725419744744529349292036003019736947916631977670511643028313546524320289326918867985210245276108325252178630366961175861693757) (755515325391578434218441275950953943361159215303830700636001280442844123212574137612439794957227346208493616612240175058273922505168599646514319790559985664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G007082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G007082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G007082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G007082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((965682261863 : Int) * 549755813888 - (482841130931 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G007082F01LogUp - q11EdgeS004G007082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (965682261862 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (482841130931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (965682261862 : Int) = (1 : Int) * 1099511627776 * (482841130931 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G007082F01LogUp - q11EdgeS004G007082F01LogDown) / q11EdgeS004G007082F01LogDown) = N3.frac (1) (965682261862) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (547898261954992415810156480703477479032035217216681742132266558969880941989114643394981013661646310706800526500045065509182238203442315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (755515325391578434218441275950953943361159215303830700636001280442844123212574137612439794957227346208493616612240175058273922505168599646514319790559985664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (290873400275757697174099891241117268194046297891974819744860492970494987436841042980789321058532528290270042395712467397435460164489910863908013119365594480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-71109812466194667787266268154682018078369672334257695481391556670477967628324050478424943995055598421994481274562097605897151010580728 : Int) * 755515325391578434218441275950953943361159215303830700636001280442844123212574137612439794957227346208493616612240175058273922505168599646514319790559985664 - (539235554759467725419744744529349292036003019736947916631977670511643028313546524320289326918867985210245276108325252178630366961175861693757 : Int) * 547898261954992415810156480703477479032035217216681742132266558969880941989114643394981013661646310706800526500045065509182238203442315) * (290873400275757697174099891241117268194046297891974819744860492970494987436841042980789321058532528290270042395712467397435460164489910863908013119365594480640 : Int) = (-37751448364172254758215528175687366984359342619563013749002774526479295388851371727421381398947929286737153528165433720146800189471519027896025190460299700413 : Int) * 547898261954992415810156480703477479032035217216681742132266558969880941989114643394981013661646310706800526500045065509182238203442315 * 755515325391578434218441275950953943361159215303830700636001280442844123212574137612439794957227346208493616612240175058273922505168599646514319790559985664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082F01LogY) * q11EdgeS004G007082F01LogP6) / ((1 : Rat) - (q11EdgeS004G007082F01LogY ^ 2))))) = N3.frac (-37751448364172254758215528175687366984359342619563013749002774526479295388851371727421381398947929286737153528165433720146800189471519027896025190460299700413) (290873400275757697174099891241117268194046297891974819744860492970494987436841042980789321058532528290270042395712467397435460164489910863908013119365594480640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G007082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (290873400275757697174099891241117268194046297891974819744860492970494987436841042980789321058532528290270042395712467397435460164489910863908013119365594480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (27739849116874475209627141117202498263744954861829263662801789567040919059452156351164753061154606656100277175494429340117975250672331892386246978699264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37751448364172254758215528175687366984359342619563013749002774526479295388851371727421381398947929286737153528165433720146800189471519027896025190460299700413 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 290873400275757697174099891241117268194046297891974819744860492970494987436841042980789321058532528290270042395712467397435460164489910863908013119365594480640) * (27739849116874475209627141117202498263744954861829263662801789567040919059452156351164753061154606656100277175494429340117975250672331892386246978699264000000000000000000000 : Int) = (73310934146874543223782143965315262936168863452937532260991238345145152904751557659342595013817797457884202371399592329822751582592835064273177196556820854997556210100598227 : Int) * 290873400275757697174099891241117268194046297891974819744860492970494987436841042980789321058532528290270042395712467397435460164489910863908013119365594480640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082F01LogY) * q11EdgeS004G007082F01LogP6) / ((1 : Rat) - (q11EdgeS004G007082F01LogY ^ 2))))) + ((q11EdgeS004G007082F01LogK : Rat) * L2.lo)) = N3.frac (73310934146874543223782143965315262936168863452937532260991238345145152904751557659342595013817797457884202371399592329822751582592835064273177196556820854997556210100598227) (27739849116874475209627141117202498263744954861829263662801789567040919059452156351164753061154606656100277175494429340117975250672331892386246978699264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (547898261954992415810156480703477479032035217216681742132266558969880941989114643394981013661646310706800526500045065509182238203442315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (755515325391578434218441275950953943361159215303830700636001280442844123212574137612439794957227346208493616612240175058273922505168599646514319790559985664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (290873400275757697174099891241117268194046297891974819744860492970494987436841042980789321058532528290270042395712467397435460164489910863908013119365594480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-71109812466194667787266268154682018078369672334257695481391556670477967628324050478424943995055598421994481274562097605897151010580728 : Int) * 755515325391578434218441275950953943361159215303830700636001280442844123212574137612439794957227346208493616612240175058273922505168599646514319790559985664 + (539235554759467725419744744529349292036003019736947916631977670511643028313546524320289326918867985210245276108325252178630366961175861693757 : Int) * 547898261954992415810156480703477479032035217216681742132266558969880941989114643394981013661646310706800526500045065509182238203442315) * (290873400275757697174099891241117268194046297891974819744860492970494987436841042980789321058532528290270042395712467397435460164489910863908013119365594480640 : Int) = (-37751448364171839546838363385538793780906055020608146026677577076583488766045077762289579968124202663955425999816821831284196779027341482513465085046795507523 : Int) * 547898261954992415810156480703477479032035217216681742132266558969880941989114643394981013661646310706800526500045065509182238203442315 * 755515325391578434218441275950953943361159215303830700636001280442844123212574137612439794957227346208493616612240175058273922505168599646514319790559985664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F01LogY) * q11EdgeS004G007082F01LogP6) / ((1 : Rat) - (q11EdgeS004G007082F01LogY ^ 2))))) = N3.frac (-37751448364171839546838363385538793780906055020608146026677577076583488766045077762289579968124202663955425999816821831284196779027341482513465085046795507523) (290873400275757697174099891241117268194046297891974819744860492970494987436841042980789321058532528290270042395712467397435460164489910863908013119365594480640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (290873400275757697174099891241117268194046297891974819744860492970494987436841042980789321058532528290270042395712467397435460164489910863908013119365594480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (965682261862 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (290873400275757697174099891241117268194046297891974819744860492970494987436841042980789321058532528290270042395712467397435460164489910863908013119365594480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37751448364171839546838363385538793780906055020608146026677577076583488766045077762289579968124202663955425999816821831284196779027341482513465085046795507523 : Int) * 965682261862 + (1 : Int) * 290873400275757697174099891241117268194046297891974819744860492970494987436841042980789321058532528290270042395712467397435460164489910863908013119365594480640) * (290873400275757697174099891241117268194046297891974819744860492970494987436841042980789321058532528290270042395712467397435460164489910863908013119365594480640 : Int) = (-37751448363870629291909475903960213885960276992331011051411541335386894823372425718147894133708055993335560385224212179301697591969662724012618168240711636803 : Int) * 290873400275757697174099891241117268194046297891974819744860492970494987436841042980789321058532528290270042395712467397435460164489910863908013119365594480640 * 965682261862 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F01LogY) * q11EdgeS004G007082F01LogP6) / ((1 : Rat) - (q11EdgeS004G007082F01LogY ^ 2))))) + ((q11EdgeS004G007082F01LogUp - q11EdgeS004G007082F01LogDown) / q11EdgeS004G007082F01LogDown)) = N3.frac (-37751448363870629291909475903960213885960276992331011051411541335386894823372425718147894133708055993335560385224212179301697591969662724012618168240711636803) (290873400275757697174099891241117268194046297891974819744860492970494987436841042980789321058532528290270042395712467397435460164489910863908013119365594480640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G007082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (290873400275757697174099891241117268194046297891974819744860492970494987436841042980789321058532528290270042395712467397435460164489910863908013119365594480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (27739849116874475209627141117202498263744954861829263662801789567040919059452156351164753061154606656100277175494429340117975250672331892386246978699264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-37751448363870629291909475903960213885960276992331011051411541335386894823372425718147894133708055993335560385224212179301697591969662724012618168240711636803 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 290873400275757697174099891241117268194046297891974819744860492970494987436841042980789321058532528290270042395712467397435460164489910863908013119365594480640) * (27739849116874475209627141117202498263744954861829263662801789567040919059452156351164753061154606656100277175494429340117975250672331892386246978699264000000000000000000000 : Int) = (73310934146903308469932117441041408097520588572737763409746065690293268047999008295362823134143576177340374401579126445996131744553885686590791643471259837681275087175551533 : Int) * 290873400275757697174099891241117268194046297891974819744860492970494987436841042980789321058532528290270042395712467397435460164489910863908013119365594480640 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F01LogY) * q11EdgeS004G007082F01LogP6) / ((1 : Rat) - (q11EdgeS004G007082F01LogY ^ 2))))) + ((q11EdgeS004G007082F01LogUp - q11EdgeS004G007082F01LogDown) / q11EdgeS004G007082F01LogDown)) + ((q11EdgeS004G007082F01LogK : Rat) * L2.hi)) = N3.frac (73310934146903308469932117441041408097520588572737763409746065690293268047999008295362823134143576177340374401579126445996131744553885686590791643471259837681275087175551533) (27739849116874475209627141117202498263744954861829263662801789567040919059452156351164753061154606656100277175494429340117975250672331892386246978699264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (27739849116874475209627141117202498263744954861829263662801789567040919059452156351164753061154606656100277175494429340117975250672331892386246978699264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2905791743783 : Int) * 27739849116874475209627141117202498263744954861829263662801789567040919059452156351164753061154606656100277175494429340117975250672331892386246978699264000000000000000000000 ≤ (73310934146874543223782143965315262936168863452937532260991238345145152904751557659342595013817797457884202371399592329822751582592835064273177196556820854997556210100598227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9176992731720890306093827432986004423742181175300322639686800219358194584710836995715980604251146003373322482328559541536355425733732520024805055311381069766209280149553152 rfl
  have hInt115 : (73310934146874543223782143965315262936168863452937532260991238345145152904751557659342595013817797457884202371399592329822751582592835064273177196556820854997556210100598227 : Int) * 1099511627776 < ((2905791743783 : Int)+1) * 27739849116874475209627141117202498263744954861829263662801789567040919059452156351164753061154606656100277175494429340117975250672331892386246978699264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18562856385153584903533313684216493840002773686528941023114989347682724474741319355448772456903460652726954693165869798581619824938599372361441923387882930233790719850446847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082F01LogY) * q11EdgeS004G007082F01LogP6) / ((1 : Rat) - (q11EdgeS004G007082F01LogY ^ 2))))) + ((q11EdgeS004G007082F01LogK : Rat) * L2.lo))) = N3.frac (2905791743783) 1099511627776 := root129_rdn_cert (2905791743783 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (27739849116874475209627141117202498263744954861829263662801789567040919059452156351164753061154606656100277175494429340117975250672331892386246978699264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2905791743785 : Int)-1) * 27739849116874475209627141117202498263744954861829263662801789567040919059452156351164753061154606656100277175494429340117975250672331892386246978699264000000000000000000000 < (73310934146903308469932117441041408097520588572737763409746065690293268047999008295362823134143576177340374401579126445996131744553885686590791643471259837681275087175551533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13064866232581068411344976275284957097257984621949668778525667622597139098066199686796978787133089739855198901952840319279666230639454831707304525017336575626968319402180607 rfl
  have hInt119 : (73310934146903308469932117441041408097520588572737763409746065690293268047999008295362823134143576177340374401579126445996131744553885686590791643471259837681275087175551533 : Int) * 1099511627776 ≤ (2905791743785 : Int) * 27739849116874475209627141117202498263744954861829263662801789567040919059452156351164753061154606656100277175494429340117975250672331892386246978699264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14674982884293406798282164841917541166486970239879594884276121944443779961385956664367774274021516916245078273541589020838309020032877060678942453681927424373031680597819392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F01LogY) * q11EdgeS004G007082F01LogP6) / ((1 : Rat) - (q11EdgeS004G007082F01LogY ^ 2))))) + ((q11EdgeS004G007082F01LogUp - q11EdgeS004G007082F01LogDown) / q11EdgeS004G007082F01LogDown)) + ((q11EdgeS004G007082F01LogK : Rat) * L2.hi))) = N3.frac (2905791743785) 1099511627776 := root129_rup_cert (2905791743785 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G007082F01LogPositive.lo = N3.frac (2905791743783) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G007082F01LogPositive.hi = N3.frac (2905791743785) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2905791743783 : Int) * 1099511627776 = (2905791743783 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082F01LogY) * q11EdgeS004G007082F01LogP6) / ((1 : Rat) - (q11EdgeS004G007082F01LogY ^ 2))))) + ((q11EdgeS004G007082F01LogK : Rat) * L2.lo))) = q11EdgeS004G007082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2905791743785 : Int) * 1099511627776 = (2905791743785 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G007082F01LogY * q11EdgeS004G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F01LogY) * q11EdgeS004G007082F01LogP6) / ((1 : Rat) - (q11EdgeS004G007082F01LogY ^ 2))))) + ((q11EdgeS004G007082F01LogUp - q11EdgeS004G007082F01LogDown) / q11EdgeS004G007082F01LogDown)) + ((q11EdgeS004G007082F01LogK : Rat) * L2.hi))) = q11EdgeS004G007082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G007082F01LogValue : QI := ⟨((2905791743783 : Rat) / 1099511627776), ((2905791743785 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G007082F01LogValue_exact : logI q11EdgeS004G007082F01LogArgument = q11EdgeS004G007082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G007082F01LogArgument q11EdgeS004G007082F01LogK q11EdgeS004G007082F01LogPositive q11EdgeS004G007082F01LogValue q11EdgeS004G007082F01LogK_exact q11EdgeS004G007082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F01LogArgument = N3.frac (667831908626272146098204676018898788798281) (47523974624823898854523964213232025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (47523974624823898854523964213232025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47523974624823898854523964213232024999999 rfl
  have hInt7 : (0 : Int) * 47523974624823898854523964213232025000000 < (667831908626272146098204676018898788798281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 667831908626272146098204676018898788798280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G007082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082F01LogPositive.lo = N3.frac (2905791743783) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G007082F01LogPositive.hi = N3.frac (2905791743785) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G007082F01LogValue.lo = N3.frac (2905791743783) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G007082F01LogValue.hi = N3.frac (2905791743785) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2905791743783 : Int) * 1099511627776 = (2905791743783 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G007082F01LogPositive.lo = q11EdgeS004G007082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2905791743785 : Int) * 1099511627776 = (2905791743785 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G007082F01LogPositive.hi = q11EdgeS004G007082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G007082F01AtanMagnitude : Rat := ((805576321441703501341 : Rat) / 137399777870000000000)
def q11EdgeS004G007082F01AtanReduced : Rat := ((137399777870000000000 : Rat) / 805576321441703501341)
def q11EdgeS004G007082F01AtanRatio : Rat := ((-15057482938923735373 : Rat) / 197629709625694941492)
def q11EdgeS004G007082F01AtanDown : Rat := ((-10471526275 : Rat) / 137438953472)
def q11EdgeS004G007082F01AtanUp : Rat := ((-83772210199 : Rat) / 1099511627776)
def q11EdgeS004G007082F01AtanIndex : Nat := 1
theorem q11EdgeS004G007082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G007082F01AtanArgument = q11EdgeS004G007082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G007082F01AtanArgument = N3.frac (805576321441703501341) (137399777870000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (0 : Int) * 137399777870000000000 ≤ (805576321441703501341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 805576321441703501341 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G007082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G007082F01AtanMagnitude = N3.frac (805576321441703501341) (137399777870000000000) := rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (805576321441703501341 : Int) * 137399777870000000000 = (805576321441703501341 : Int) * 137399777870000000000 := rfl
  have hBridge11 : q11EdgeS004G007082F01AtanArgument = q11EdgeS004G007082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G007082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G007082F01AtanMagnitude = q11EdgeS004G007082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G007082F01AtanMagnitude = N3.frac (805576321441703501341) (137399777870000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (1 : Int) * 137399777870000000000 < (805576321441703501341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 668176543571703501340 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G007082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (805576321441703501341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (805576321441703501341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 137399777870000000000 * (805576321441703501341 : Int) = (137399777870000000000 : Int) * 1 * (805576321441703501341 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G007082F01AtanMagnitude) = N3.frac (137399777870000000000) (805576321441703501341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G007082F01AtanReduced = N3.frac (137399777870000000000) (805576321441703501341) := rfl
  have hInt14 : (805576321441703501341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (805576321441703501341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (137399777870000000000 : Int) * 805576321441703501341 = (137399777870000000000 : Int) * 805576321441703501341 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G007082F01AtanMagnitude) = q11EdgeS004G007082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G007082F01AtanIndex_exact : atIdx q11EdgeS004G007082F01AtanReduced = q11EdgeS004G007082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G007082F01AtanReduced = N3.frac (137399777870000000000) (805576321441703501341) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (805576321441703501341 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805576321441703501340 rfl
  have hInt12 : (1 : Int) * 805576321441703501341 ≤ (137399777870000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293621901518296498659 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (805576321441703501341 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805576321441703501340 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (137399777870000000000 : Int) * 8 < (3 : Int) * 805576321441703501341 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1317530741365110504022 rfl
  have hBridge25 : q11EdgeS004G007082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G007082F01AtanIndex]
theorem q11EdgeS004G007082F01AtanRatio_exact : (q11EdgeS004G007082F01AtanReduced - (q11EdgeS004G007082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G007082F01AtanReduced * ((q11EdgeS004G007082F01AtanIndex : Rat) / 4)) = q11EdgeS004G007082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G007082F01AtanReduced = N3.frac (137399777870000000000) (805576321441703501341) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G007082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G007082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G007082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G007082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (805576321441703501341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3222305285766814005364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((137399777870000000000 : Int) * 4 - (1 : Int) * 805576321441703501341) * (3222305285766814005364 : Int) = (-255977209961703501341 : Int) * 805576321441703501341 * 4 := rfl
  have hBridge16 : (q11EdgeS004G007082F01AtanReduced - ((q11EdgeS004G007082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-255977209961703501341) (3222305285766814005364) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (805576321441703501341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (805576321441703501341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137399777870000000000 : Int) * (1 : Int) * (805576321441703501341 : Int) = (34349944467500000000 : Int) * 805576321441703501341 * 4 := rfl
  have hBridge22 : (q11EdgeS004G007082F01AtanReduced * ((q11EdgeS004G007082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (34349944467500000000) (805576321441703501341) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (805576321441703501341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (805576321441703501341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 805576321441703501341 + (34349944467500000000 : Int) * 1) * (805576321441703501341 : Int) = (839926265909203501341 : Int) * 1 * 805576321441703501341 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G007082F01AtanReduced * ((q11EdgeS004G007082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (839926265909203501341) (805576321441703501341) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3222305285766814005364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (805576321441703501341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (197629709625694941492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (839926265909203501341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-255977209961703501341 : Int) * 805576321441703501341 * (197629709625694941492 : Int) = (-15057482938923735373 : Int) * 3222305285766814005364 * (839926265909203501341 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082F01AtanReduced - ((q11EdgeS004G007082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082F01AtanReduced * ((q11EdgeS004G007082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-15057482938923735373) (197629709625694941492) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G007082F01AtanRatio = N3.frac (-15057482938923735373) (197629709625694941492) := rfl
  have hInt35 : (197629709625694941492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (197629709625694941492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-15057482938923735373 : Int) * 197629709625694941492 = (-15057482938923735373 : Int) * 197629709625694941492 := rfl
  have hBridge38 : ((q11EdgeS004G007082F01AtanReduced - ((q11EdgeS004G007082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082F01AtanReduced * ((q11EdgeS004G007082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G007082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G007082F01AtanDown_exact : rdn q11EdgeS004G007082F01AtanRatio = q11EdgeS004G007082F01AtanDown := by
  have hBridge1 : q11EdgeS004G007082F01AtanRatio = N3.frac (-15057482938923735373) (197629709625694941492) := rfl
  have hInt2 : 0 < (197629709625694941492 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-83772210200 : Int) * 197629709625694941492 ≤ (-15057482938923735373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143295290255025097952 rfl
  have hInt4 : (-15057482938923735373 : Int) * 1099511627776 < ((-83772210200 : Int)+1) * 197629709625694941492 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54334419370669843539 rfl
  have hBridge5 : (rdn q11EdgeS004G007082F01AtanRatio) = N3.frac (-83772210200) 1099511627776 := root129_rdn_cert (-83772210200 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082F01AtanDown = N3.frac (-10471526275) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-83772210200 : Int) * 137438953472 = (-10471526275 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G007082F01AtanRatio) = q11EdgeS004G007082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G007082F01AtanUp_exact : rup q11EdgeS004G007082F01AtanRatio = q11EdgeS004G007082F01AtanUp := by
  have hBridge1 : q11EdgeS004G007082F01AtanRatio = N3.frac (-15057482938923735373) (197629709625694941492) := rfl
  have hInt2 : 0 < (197629709625694941492 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-83772210199 : Int)-1) * 197629709625694941492 < (-15057482938923735373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143295290255025097951 rfl
  have hInt4 : (-15057482938923735373 : Int) * 1099511627776 ≤ (-83772210199 : Int) * 197629709625694941492 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54334419370669843540 rfl
  have hBridge5 : (rup q11EdgeS004G007082F01AtanRatio) = N3.frac (-83772210199) 1099511627776 := root129_rup_cert (-83772210199 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082F01AtanUp = N3.frac (-83772210199) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-83772210199 : Int) * 1099511627776 = (-83772210199 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G007082F01AtanRatio) = q11EdgeS004G007082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G007082F01AtanH0 : Rat := ((237626756759860150065592912781888777747000678512040243656132579212764772989280612267977416732135056074994189806351 : Rat) / (99 * 2 ^ 370))
def q11EdgeS004G007082F01AtanH1 : Rat := ((4186813739610966246722104837490553866968936785550495888200575726616275123830178521478060713 : Rat) / (99 * 2 ^ 296))
def q11EdgeS004G007082F01AtanH2 : Rat := ((664504384242045583660177921249713879384056008321423172816459351114971 : Rat) / (495 * 2 ^ 222))
def q11EdgeS004G007082F01AtanH3 : Rat := ((35165649021890996183686430527423347980609358319 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G007082F01AtanH4 : Rat := ((206797249483512251021999 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G007082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082F01AtanP1 : Rat := ((109652862528015375625 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G007082F01AtanP2 : Rat := ((12023750260587838513372814396409844140625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G007082F01AtanP3 : Rat := ((1318438634395427305650633557506530114177213224109814697265625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G007082F01AtanP4 : Rat := ((144570570328986114556354335269333573594758741835543962188900469094604644775390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G007082F01AtanP5 : Rat := ((15852576873881093015944196251272681745187276646846647382379868240739026452841304371166324615478515625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G007082F01AtanP6 : Rat := ((1738280432666479229573006331641059593429401546298638575238283913159168381219582036205310448164610048985540866851806640625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G007082F01AtanH6_exact : hsum (-q11EdgeS004G007082F01AtanDown ^ 2) 6 0 = q11EdgeS004G007082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G007082F01AtanDown = N3.frac (-10471526275) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10471526275 : Int) * (-10471526275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (109652862528015375625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F01AtanDown ^ 2) = (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) := pow_two q11EdgeS004G007082F01AtanDown
  have hBridge8 : (q11EdgeS004G007082F01AtanDown ^ 2) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F01AtanDown ^ 2)) = N3.frac (-109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G007082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G007082F01AtanH5_exact : hsum (-q11EdgeS004G007082F01AtanDown ^ 2) 5 1 = q11EdgeS004G007082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G007082F01AtanDown = N3.frac (-10471526275) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10471526275 : Int) * (-10471526275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (109652862528015375625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F01AtanDown ^ 2) = (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) := pow_two q11EdgeS004G007082F01AtanDown
  have hBridge8 : (q11EdgeS004G007082F01AtanDown ^ 2) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F01AtanDown ^ 2)) = N3.frac (-109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-109652862528015375625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F01AtanDown ^ 2)) * q11EdgeS004G007082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082F01AtanDown ^ 2)) * q11EdgeS004G007082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082F01AtanDown ^ 2)) * q11EdgeS004G007082F01AtanH6)) = q11EdgeS004G007082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F01AtanDown ^ 2) 5 0 q11EdgeS004G007082F01AtanH6 q11EdgeS004G007082F01AtanH5 q11EdgeS004G007082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_602943777165cc6b : q11EdgeS004G007082F01AtanH4 = N3.frac (206797249483512251021999) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G007082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F01AtanH4_exact : hsum (-q11EdgeS004G007082F01AtanDown ^ 2) 4 2 = q11EdgeS004G007082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G007082F01AtanDown = N3.frac (-10471526275) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10471526275 : Int) * (-10471526275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (109652862528015375625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F01AtanDown ^ 2) = (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) := pow_two q11EdgeS004G007082F01AtanDown
  have hBridge8 : (q11EdgeS004G007082F01AtanDown ^ 2) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F01AtanDown ^ 2)) = N3.frac (-109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F01AtanH4 = N3.frac (206797249483512251021999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_602943777165cc6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-109652862528015375625 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-109652862528015375625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F01AtanDown ^ 2)) * q11EdgeS004G007082F01AtanH5) = N3.frac (-109652862528015375625) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-109652862528015375625 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206797249483512251021999 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082F01AtanDown ^ 2)) * q11EdgeS004G007082F01AtanH5)) = N3.frac (206797249483512251021999) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206797249483512251021999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206797249483512251021999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082F01AtanDown ^ 2)) * q11EdgeS004G007082F01AtanH5)) = q11EdgeS004G007082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F01AtanDown ^ 2) 4 1 q11EdgeS004G007082F01AtanH5 q11EdgeS004G007082F01AtanH4 q11EdgeS004G007082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b7b5e518726c9486 : q11EdgeS004G007082F01AtanH3 = N3.frac (35165649021890996183686430527423347980609358319) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G007082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F01AtanH3_exact : hsum (-q11EdgeS004G007082F01AtanDown ^ 2) 3 3 = q11EdgeS004G007082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G007082F01AtanDown = N3.frac (-10471526275) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10471526275 : Int) * (-10471526275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (109652862528015375625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F01AtanDown ^ 2) = (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) := pow_two q11EdgeS004G007082F01AtanDown
  have hBridge8 : (q11EdgeS004G007082F01AtanDown ^ 2) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F01AtanDown ^ 2)) = N3.frac (-109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F01AtanH3 = N3.frac (35165649021890996183686430527423347980609358319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b7b5e518726c9486
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F01AtanH4 = N3.frac (206797249483512251021999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_602943777165cc6b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-109652862528015375625 : Int) * (206797249483512251021999 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-22675910368787267500878173778808092123374375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F01AtanDown ^ 2)) * q11EdgeS004G007082F01AtanH4) = N3.frac (-22675910368787267500878173778808092123374375) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-22675910368787267500878173778808092123374375 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35165649021890996183686430527423347980609358319 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082F01AtanDown ^ 2)) * q11EdgeS004G007082F01AtanH4)) = N3.frac (35165649021890996183686430527423347980609358319) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35165649021890996183686430527423347980609358319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35165649021890996183686430527423347980609358319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082F01AtanDown ^ 2)) * q11EdgeS004G007082F01AtanH4)) = q11EdgeS004G007082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F01AtanDown ^ 2) 3 2 q11EdgeS004G007082F01AtanH4 q11EdgeS004G007082F01AtanH3 q11EdgeS004G007082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d6022478114a17d5 : q11EdgeS004G007082F01AtanH2 = N3.frac (664504384242045583660177921249713879384056008321423172816459351114971) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G007082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F01AtanH2_exact : hsum (-q11EdgeS004G007082F01AtanDown ^ 2) 2 4 = q11EdgeS004G007082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G007082F01AtanDown = N3.frac (-10471526275) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10471526275 : Int) * (-10471526275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (109652862528015375625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F01AtanDown ^ 2) = (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) := pow_two q11EdgeS004G007082F01AtanDown
  have hBridge8 : (q11EdgeS004G007082F01AtanDown ^ 2) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F01AtanDown ^ 2)) = N3.frac (-109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F01AtanH2 = N3.frac (664504384242045583660177921249713879384056008321423172816459351114971) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d6022478114a17d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F01AtanH3 = N3.frac (35165649021890996183686430527423347980609358319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b7b5e518726c9486
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-109652862528015375625 : Int) * (35165649021890996183686430527423347980609358319 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-550859153986550251566140430804395957692663227291199218171000510625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F01AtanDown ^ 2)) * q11EdgeS004G007082F01AtanH3) = N3.frac (-550859153986550251566140430804395957692663227291199218171000510625) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-550859153986550251566140430804395957692663227291199218171000510625 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (664504384242045583660177921249713879384056008321423172816459351114971 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082F01AtanDown ^ 2)) * q11EdgeS004G007082F01AtanH3)) = N3.frac (664504384242045583660177921249713879384056008321423172816459351114971) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (664504384242045583660177921249713879384056008321423172816459351114971 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (664504384242045583660177921249713879384056008321423172816459351114971 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082F01AtanDown ^ 2)) * q11EdgeS004G007082F01AtanH3)) = q11EdgeS004G007082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F01AtanDown ^ 2) 2 3 q11EdgeS004G007082F01AtanH3 q11EdgeS004G007082F01AtanH2 q11EdgeS004G007082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ddee153e841d1c63 : q11EdgeS004G007082F01AtanH1 = N3.frac (4186813739610966246722104837490553866968936785550495888200575726616275123830178521478060713) (((99 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G007082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F01AtanH1_exact : hsum (-q11EdgeS004G007082F01AtanDown ^ 2) 1 5 = q11EdgeS004G007082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G007082F01AtanDown = N3.frac (-10471526275) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10471526275 : Int) * (-10471526275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (109652862528015375625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F01AtanDown ^ 2) = (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) := pow_two q11EdgeS004G007082F01AtanDown
  have hBridge8 : (q11EdgeS004G007082F01AtanDown ^ 2) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F01AtanDown ^ 2)) = N3.frac (-109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F01AtanH1 = N3.frac (4186813739610966246722104837490553866968936785550495888200575726616275123830178521478060713) (((99 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ddee153e841d1c63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F01AtanH2 = N3.frac (664504384242045583660177921249713879384056008321423172816459351114971) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d6022478114a17d5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-109652862528015375625 : Int) * (664504384242045583660177921249713879384056008321423172816459351114971 : Int) * (((99 * 2 ^ 296 : Nat) : Int) : Int) = (-14572961578911306206564394853788590199716776385497628736463950177136306931703435025196375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F01AtanDown ^ 2)) * q11EdgeS004G007082F01AtanH2) = N3.frac (-14572961578911306206564394853788590199716776385497628736463950177136306931703435025196375) (((99 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 296 : Nat) : Int) + (-14572961578911306206564394853788590199716776385497628736463950177136306931703435025196375 : Int) * 3) * (((99 * 2 ^ 296 : Nat) : Int) : Int) = (4186813739610966246722104837490553866968936785550495888200575726616275123830178521478060713 : Int) * 3 * ((99 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082F01AtanDown ^ 2)) * q11EdgeS004G007082F01AtanH2)) = N3.frac (4186813739610966246722104837490553866968936785550495888200575726616275123830178521478060713) (((99 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (4186813739610966246722104837490553866968936785550495888200575726616275123830178521478060713 : Int) * ((99 * 2 ^ 296 : Nat) : Int) = (4186813739610966246722104837490553866968936785550495888200575726616275123830178521478060713 : Int) * ((99 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082F01AtanDown ^ 2)) * q11EdgeS004G007082F01AtanH2)) = q11EdgeS004G007082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F01AtanDown ^ 2) 1 4 q11EdgeS004G007082F01AtanH2 q11EdgeS004G007082F01AtanH1 q11EdgeS004G007082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_85602b69cd4d26a0 : q11EdgeS004G007082F01AtanH0 = N3.frac (237626756759860150065592912781888777747000678512040243656132579212764772989280612267977416732135056074994189806351) (((99 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G007082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F01AtanH0_exact : hsum (-q11EdgeS004G007082F01AtanDown ^ 2) 0 6 = q11EdgeS004G007082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G007082F01AtanDown = N3.frac (-10471526275) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10471526275 : Int) * (-10471526275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (109652862528015375625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F01AtanDown ^ 2) = (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) := pow_two q11EdgeS004G007082F01AtanDown
  have hBridge8 : (q11EdgeS004G007082F01AtanDown ^ 2) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F01AtanDown ^ 2)) = N3.frac (-109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F01AtanH0 = N3.frac (237626756759860150065592912781888777747000678512040243656132579212764772989280612267977416732135056074994189806351) (((99 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_85602b69cd4d26a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F01AtanH1 = N3.frac (4186813739610966246722104837490553866968936785550495888200575726616275123830178521478060713) (((99 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ddee153e841d1c63
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-109652862528015375625 : Int) * (4186813739610966246722104837490553866968936785550495888200575726616275123830178521478060713 : Int) * (((99 * 2 ^ 370 : Nat) : Int) : Int) = (-459096111419967244931072198227052740236515566089591556689750317284449140737933296598532928119255963571250320625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F01AtanDown ^ 2)) * q11EdgeS004G007082F01AtanH1) = N3.frac (-459096111419967244931072198227052740236515566089591556689750317284449140737933296598532928119255963571250320625) (((99 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 370 : Nat) : Int) + (-459096111419967244931072198227052740236515566089591556689750317284449140737933296598532928119255963571250320625 : Int) * 1) * (((99 * 2 ^ 370 : Nat) : Int) : Int) = (237626756759860150065592912781888777747000678512040243656132579212764772989280612267977416732135056074994189806351 : Int) * 1 * ((99 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082F01AtanDown ^ 2)) * q11EdgeS004G007082F01AtanH1)) = N3.frac (237626756759860150065592912781888777747000678512040243656132579212764772989280612267977416732135056074994189806351) (((99 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (237626756759860150065592912781888777747000678512040243656132579212764772989280612267977416732135056074994189806351 : Int) * ((99 * 2 ^ 370 : Nat) : Int) = (237626756759860150065592912781888777747000678512040243656132579212764772989280612267977416732135056074994189806351 : Int) * ((99 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082F01AtanDown ^ 2)) * q11EdgeS004G007082F01AtanH1)) = q11EdgeS004G007082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F01AtanDown ^ 2) 0 5 q11EdgeS004G007082F01AtanH1 q11EdgeS004G007082F01AtanH0 q11EdgeS004G007082F01AtanH1_exact hBridge33
theorem q11EdgeS004G007082F01AtanP0_exact : (q11EdgeS004G007082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G007082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G007082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f6929580463bd38b : q11EdgeS004G007082F01AtanP1 = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G007082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F01AtanP1_exact : (q11EdgeS004G007082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G007082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G007082F01AtanP1 = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f6929580463bd38b
  have hBridge2 : q11EdgeS004G007082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082F01AtanDown = N3.frac (-10471526275) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10471526275 : Int) * (-10471526275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (109652862528015375625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F01AtanDown ^ 2) = (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) := pow_two q11EdgeS004G007082F01AtanDown
  have hBridge10 : (q11EdgeS004G007082F01AtanDown ^ 2) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (109652862528015375625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (109652862528015375625 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F01AtanP0 * (q11EdgeS004G007082F01AtanDown ^ 2)) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109652862528015375625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (109652862528015375625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F01AtanP0 * (q11EdgeS004G007082F01AtanDown ^ 2)) = q11EdgeS004G007082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F01AtanDown ^ 2) 0 q11EdgeS004G007082F01AtanP0 q11EdgeS004G007082F01AtanP1 q11EdgeS004G007082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a82408e8d2cf95c7 : q11EdgeS004G007082F01AtanP2 = N3.frac (12023750260587838513372814396409844140625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G007082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F01AtanP2_exact : (q11EdgeS004G007082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G007082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G007082F01AtanP2 = N3.frac (12023750260587838513372814396409844140625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a82408e8d2cf95c7
  have hBridge2 : q11EdgeS004G007082F01AtanP1 = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f6929580463bd38b
  have hBridge3 : q11EdgeS004G007082F01AtanDown = N3.frac (-10471526275) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10471526275 : Int) * (-10471526275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (109652862528015375625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F01AtanDown ^ 2) = (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) := pow_two q11EdgeS004G007082F01AtanDown
  have hBridge10 : (q11EdgeS004G007082F01AtanDown ^ 2) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109652862528015375625 : Int) * (109652862528015375625 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (12023750260587838513372814396409844140625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F01AtanP1 * (q11EdgeS004G007082F01AtanDown ^ 2)) = N3.frac (12023750260587838513372814396409844140625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12023750260587838513372814396409844140625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (12023750260587838513372814396409844140625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F01AtanP1 * (q11EdgeS004G007082F01AtanDown ^ 2)) = q11EdgeS004G007082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F01AtanDown ^ 2) 1 q11EdgeS004G007082F01AtanP1 q11EdgeS004G007082F01AtanP2 q11EdgeS004G007082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_42197e728c2df34e : q11EdgeS004G007082F01AtanP3 = N3.frac (1318438634395427305650633557506530114177213224109814697265625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G007082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F01AtanP3_exact : (q11EdgeS004G007082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G007082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G007082F01AtanP3 = N3.frac (1318438634395427305650633557506530114177213224109814697265625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_42197e728c2df34e
  have hBridge2 : q11EdgeS004G007082F01AtanP2 = N3.frac (12023750260587838513372814396409844140625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a82408e8d2cf95c7
  have hBridge3 : q11EdgeS004G007082F01AtanDown = N3.frac (-10471526275) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10471526275 : Int) * (-10471526275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (109652862528015375625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F01AtanDown ^ 2) = (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) := pow_two q11EdgeS004G007082F01AtanDown
  have hBridge10 : (q11EdgeS004G007082F01AtanDown ^ 2) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12023750260587838513372814396409844140625 : Int) * (109652862528015375625 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1318438634395427305650633557506530114177213224109814697265625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F01AtanP2 * (q11EdgeS004G007082F01AtanDown ^ 2)) = N3.frac (1318438634395427305650633557506530114177213224109814697265625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1318438634395427305650633557506530114177213224109814697265625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1318438634395427305650633557506530114177213224109814697265625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F01AtanP2 * (q11EdgeS004G007082F01AtanDown ^ 2)) = q11EdgeS004G007082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F01AtanDown ^ 2) 2 q11EdgeS004G007082F01AtanP2 q11EdgeS004G007082F01AtanP3 q11EdgeS004G007082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_03fc465efb8630ee : q11EdgeS004G007082F01AtanP4 = N3.frac (144570570328986114556354335269333573594758741835543962188900469094604644775390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G007082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F01AtanP4_exact : (q11EdgeS004G007082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G007082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G007082F01AtanP4 = N3.frac (144570570328986114556354335269333573594758741835543962188900469094604644775390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_03fc465efb8630ee
  have hBridge2 : q11EdgeS004G007082F01AtanP3 = N3.frac (1318438634395427305650633557506530114177213224109814697265625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_42197e728c2df34e
  have hBridge3 : q11EdgeS004G007082F01AtanDown = N3.frac (-10471526275) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10471526275 : Int) * (-10471526275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (109652862528015375625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F01AtanDown ^ 2) = (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) := pow_two q11EdgeS004G007082F01AtanDown
  have hBridge10 : (q11EdgeS004G007082F01AtanDown ^ 2) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1318438634395427305650633557506530114177213224109814697265625 : Int) * (109652862528015375625 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (144570570328986114556354335269333573594758741835543962188900469094604644775390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F01AtanP3 * (q11EdgeS004G007082F01AtanDown ^ 2)) = N3.frac (144570570328986114556354335269333573594758741835543962188900469094604644775390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144570570328986114556354335269333573594758741835543962188900469094604644775390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (144570570328986114556354335269333573594758741835543962188900469094604644775390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F01AtanP3 * (q11EdgeS004G007082F01AtanDown ^ 2)) = q11EdgeS004G007082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F01AtanDown ^ 2) 3 q11EdgeS004G007082F01AtanP3 q11EdgeS004G007082F01AtanP4 q11EdgeS004G007082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e007256f76d1558d : q11EdgeS004G007082F01AtanP5 = N3.frac (15852576873881093015944196251272681745187276646846647382379868240739026452841304371166324615478515625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G007082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F01AtanP5_exact : (q11EdgeS004G007082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G007082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G007082F01AtanP5 = N3.frac (15852576873881093015944196251272681745187276646846647382379868240739026452841304371166324615478515625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e007256f76d1558d
  have hBridge2 : q11EdgeS004G007082F01AtanP4 = N3.frac (144570570328986114556354335269333573594758741835543962188900469094604644775390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_03fc465efb8630ee
  have hBridge3 : q11EdgeS004G007082F01AtanDown = N3.frac (-10471526275) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10471526275 : Int) * (-10471526275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (109652862528015375625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F01AtanDown ^ 2) = (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) := pow_two q11EdgeS004G007082F01AtanDown
  have hBridge10 : (q11EdgeS004G007082F01AtanDown ^ 2) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144570570328986114556354335269333573594758741835543962188900469094604644775390625 : Int) * (109652862528015375625 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (15852576873881093015944196251272681745187276646846647382379868240739026452841304371166324615478515625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F01AtanP4 * (q11EdgeS004G007082F01AtanDown ^ 2)) = N3.frac (15852576873881093015944196251272681745187276646846647382379868240739026452841304371166324615478515625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15852576873881093015944196251272681745187276646846647382379868240739026452841304371166324615478515625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (15852576873881093015944196251272681745187276646846647382379868240739026452841304371166324615478515625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F01AtanP4 * (q11EdgeS004G007082F01AtanDown ^ 2)) = q11EdgeS004G007082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F01AtanDown ^ 2) 4 q11EdgeS004G007082F01AtanP4 q11EdgeS004G007082F01AtanP5 q11EdgeS004G007082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_daf0c2ee30ebc137 : q11EdgeS004G007082F01AtanP6 = N3.frac (1738280432666479229573006331641059593429401546298638575238283913159168381219582036205310448164610048985540866851806640625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G007082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F01AtanP6_exact : (q11EdgeS004G007082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G007082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G007082F01AtanP6 = N3.frac (1738280432666479229573006331641059593429401546298638575238283913159168381219582036205310448164610048985540866851806640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_daf0c2ee30ebc137
  have hBridge2 : q11EdgeS004G007082F01AtanP5 = N3.frac (15852576873881093015944196251272681745187276646846647382379868240739026452841304371166324615478515625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e007256f76d1558d
  have hBridge3 : q11EdgeS004G007082F01AtanDown = N3.frac (-10471526275) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10471526275 : Int) * (-10471526275 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (109652862528015375625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F01AtanDown ^ 2) = (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanDown) := pow_two q11EdgeS004G007082F01AtanDown
  have hBridge10 : (q11EdgeS004G007082F01AtanDown ^ 2) = N3.frac (109652862528015375625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15852576873881093015944196251272681745187276646846647382379868240739026452841304371166324615478515625 : Int) * (109652862528015375625 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1738280432666479229573006331641059593429401546298638575238283913159168381219582036205310448164610048985540866851806640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F01AtanP5 * (q11EdgeS004G007082F01AtanDown ^ 2)) = N3.frac (1738280432666479229573006331641059593429401546298638575238283913159168381219582036205310448164610048985540866851806640625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1738280432666479229573006331641059593429401546298638575238283913159168381219582036205310448164610048985540866851806640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1738280432666479229573006331641059593429401546298638575238283913159168381219582036205310448164610048985540866851806640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F01AtanP5 * (q11EdgeS004G007082F01AtanDown ^ 2)) = q11EdgeS004G007082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F01AtanDown ^ 2) 5 q11EdgeS004G007082F01AtanP5 q11EdgeS004G007082F01AtanP6 q11EdgeS004G007082F01AtanP5_exact hBridge19
def q11EdgeS004G007082F01AtanSeries : QI := ⟨((-611038195981563709739495657400772682928927262532019302049211532078559647176188224241435634517098982233237054507837507556598478784373737915227590425 : Rat) / (1287 * 2 ^ 481)), ((-611038195974251969418858323383150814036722502838068939194887144588401308610746394051340658001077515554902317334786968076735573979418483939770347751 : Rat) / (1287 * 2 ^ 481))⟩
def q11EdgeS004G007082F01AtanShifted : QI := ⟨((647286721422269099300546623119900174358477481360951275616988901460925195039842372631338088012555366836545248665922603697280540884797105201117541217048682189541139 : Rat) / (613689422607421875 * 2 ^ 481)), ((647286721425755608784221671735665076902192587482455860404509391501035597170953884919549142922960344678263003502778204124618995058060776728085070920568968793829613 : Rat) / (613689422607421875 * 2 ^ 481))⟩
def q11EdgeS004G007082F01AtanPositive : QI := ⟨((5371326424201812476807679734816925134843464767205389481772666506175788779250759972759304829173746593236772609880928032535326517457670013113466735676966704306704147 : Rat) / (613689422607421875 * 2 ^ 481)), ((5371326424205298986310512624086379812862625218417492196955592030326968945858436536159871371086815366326020510146644841720459815592426463054523666361909625146323181 : Rat) / (613689422607421875 * 2 ^ 481))⟩
def q11EdgeS004G007082F01AtanValue : QI := ⟨((770681305731 : Rat) / 549755813888), ((192670326433 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_7462fa982b027ff0 : q11EdgeS004G007082F01AtanSeries.lo = N3.frac (-611038195981563709739495657400772682928927262532019302049211532078559647176188224241435634517098982233237054507837507556598478784373737915227590425) (((1287 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G007082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_438016be9767b1ed : q11EdgeS004G007082F01AtanSeries.hi = N3.frac (-611038195974251969418858323383150814036722502838068939194887144588401308610746394051340658001077515554902317334786968076735573979418483939770347751) (((1287 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G007082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F01AtanSeries_exact : atser q11EdgeS004G007082F01AtanRatio = q11EdgeS004G007082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G007082F01AtanRatio q11EdgeS004G007082F01AtanDown q11EdgeS004G007082F01AtanUp q11EdgeS004G007082F01AtanH0 q11EdgeS004G007082F01AtanP6 q11EdgeS004G007082F01AtanSeries
    q11EdgeS004G007082F01AtanDown_exact q11EdgeS004G007082F01AtanUp_exact q11EdgeS004G007082F01AtanH0_exact q11EdgeS004G007082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F01AtanDown = N3.frac (-10471526275) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G007082F01AtanUp = N3.frac (-83772210199) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082F01AtanH0 = N3.frac (237626756759860150065592912781888777747000678512040243656132579212764772989280612267977416732135056074994189806351) (((99 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_85602b69cd4d26a0
  have hBridge7 : q11EdgeS004G007082F01AtanP6 = N3.frac (1738280432666479229573006331641059593429401546298638575238283913159168381219582036205310448164610048985540866851806640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_daf0c2ee30ebc137
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-10471526275 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10471526274 rfl
  have hBridge11 : q11EdgeS004G007082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-10471526275 : Int) * (237626756759860150065592912781888777747000678512040243656132579212764772989280612267977416732135056074994189806351 : Int) * (((99 * 2 ^ 407 : Nat) : Int) : Int) = (-2488314827053909426737299159649331680305352907481657315302594368109985135751662224712212860417176876537900029029541658372525 : Int) * 137438953472 * ((99 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanH0) = N3.frac (-2488314827053909426737299159649331680305352907481657315302594368109985135751662224712212860417176876537900029029541658372525) (((99 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G007082F01AtanDown) = N3.frac (10471526275) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-10471526275) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (10471526275 : Int) * (1738280432666479229573006331641059593429401546298638575238283913159168381219582036205310448164610048985540866851806640625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (18202449223985405564215492832520719401436795649591822837336254382556049961090069836641909652487739653081128282324969768524169921875 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G007082F01AtanDown) * q11EdgeS004G007082F01AtanP6) = N3.frac (18202449223985405564215492832520719401436795649591822837336254382556049961090069836641909652487739653081128282324969768524169921875) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (18202449223985405564215492832520719401436795649591822837336254382556049961090069836641909652487739653081128282324969768524169921875 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (18202449223985405564215492832520719401436795649591822837336254382556049961090069836641909652487739653081128282324969768524169921875 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G007082F01AtanDown) * q11EdgeS004G007082F01AtanP6) / (13 : Rat)) = N3.frac (18202449223985405564215492832520719401436795649591822837336254382556049961090069836641909652487739653081128282324969768524169921875) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-2488314827053909426737299159649331680305352907481657315302594368109985135751662224712212860417176876537900029029541658372525 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (18202449223985405564215492832520719401436795649591822837336254382556049961090069836641909652487739653081128282324969768524169921875 : Int) * ((99 * 2 ^ 407 : Nat) : Int)) * (((1287 * 2 ^ 481 : Nat) : Int) : Int) = (-611038195981563709739495657400772682928927262532019302049211532078559647176188224241435634517098982233237054507837507556598478784373737915227590425 : Int) * ((99 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanH0) - (((-q11EdgeS004G007082F01AtanDown) * q11EdgeS004G007082F01AtanP6) / (13 : Rat))) = N3.frac (-611038195981563709739495657400772682928927262532019302049211532078559647176188224241435634517098982233237054507837507556598478784373737915227590425) (((1287 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-2488314827053909426737299159649331680305352907481657315302594368109985135751662224712212860417176876537900029029541658372525 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (18202449223985405564215492832520719401436795649591822837336254382556049961090069836641909652487739653081128282324969768524169921875 : Int) * ((99 * 2 ^ 407 : Nat) : Int)) * (((1287 * 2 ^ 481 : Nat) : Int) : Int) = (-611038195981560105654549308290470968261346423429577817563672912897637854597820478143543338683271327135125861935386197493198578440359570129583059175 : Int) * ((99 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanH0) + (((-q11EdgeS004G007082F01AtanDown) * q11EdgeS004G007082F01AtanP6) / (13 : Rat))) = N3.frac (-611038195981560105654549308290470968261346423429577817563672912897637854597820478143543338683271327135125861935386197493198578440359570129583059175) (((1287 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-83772210199 : Int) * 137438953472 - (-10471526275 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G007082F01AtanUp - q11EdgeS004G007082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-611038195981560105654549308290470968261346423429577817563672912897637854597820478143543338683271327135125861935386197493198578440359570129583059175 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 481 : Nat) : Int)) * (((1287 * 2 ^ 481 : Nat) : Int) : Int) = (-611038195974251969418858323383150814036722502838068939194887144588401308610746394051340658001077515554902317334786968076735573979418483939770347751 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanH0) + (((-q11EdgeS004G007082F01AtanDown) * q11EdgeS004G007082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G007082F01AtanUp - q11EdgeS004G007082F01AtanDown)) = N3.frac (-611038195974251969418858323383150814036722502838068939194887144588401308610746394051340658001077515554902317334786968076735573979418483939770347751) (((1287 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G007082F01AtanSeries.lo = N3.frac (-611038195981563709739495657400772682928927262532019302049211532078559647176188224241435634517098982233237054507837507556598478784373737915227590425) (((1287 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7462fa982b027ff0
  have hBridge53 : q11EdgeS004G007082F01AtanSeries.hi = N3.frac (-611038195974251969418858323383150814036722502838068939194887144588401308610746394051340658001077515554902317334786968076735573979418483939770347751) (((1287 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_438016be9767b1ed
  have hInt54 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-611038195981563709739495657400772682928927262532019302049211532078559647176188224241435634517098982233237054507837507556598478784373737915227590425 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) = (-611038195981563709739495657400772682928927262532019302049211532078559647176188224241435634517098982233237054507837507556598478784373737915227590425 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanH0) - (((-q11EdgeS004G007082F01AtanDown) * q11EdgeS004G007082F01AtanP6) / (13 : Rat))) = q11EdgeS004G007082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-611038195974251969418858323383150814036722502838068939194887144588401308610746394051340658001077515554902317334786968076735573979418483939770347751 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) = (-611038195974251969418858323383150814036722502838068939194887144588401308610746394051340658001077515554902317334786968076735573979418483939770347751 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G007082F01AtanDown * q11EdgeS004G007082F01AtanH0) + (((-q11EdgeS004G007082F01AtanDown) * q11EdgeS004G007082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G007082F01AtanUp - q11EdgeS004G007082F01AtanDown)) = q11EdgeS004G007082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ddc9dacbbc6f0367 : q11EdgeS004G007082F01AtanShifted.lo = N3.frac (647286721422269099300546623119900174358477481360951275616988901460925195039842372631338088012555366836545248665922603697280540884797105201117541217048682189541139) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G007082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68baeb52d08aafe8 : q11EdgeS004G007082F01AtanShifted.hi = N3.frac (647286721425755608784221671735665076902192587482455860404509391501035597170953884919549142922960344678263003502778204124618995058060776728085070920568968793829613) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G007082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F01AtanShifted_exact : atanS q11EdgeS004G007082F01AtanReduced = q11EdgeS004G007082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G007082F01AtanReduced q11EdgeS004G007082F01AtanRatio q11EdgeS004G007082F01AtanIndex q11EdgeS004G007082F01AtanSeries q11EdgeS004G007082F01AtanShifted
    q11EdgeS004G007082F01AtanIndex_exact q11EdgeS004G007082F01AtanRatio_exact q11EdgeS004G007082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G007082F01AtanSeries.lo = N3.frac (-611038195981563709739495657400772682928927262532019302049211532078559647176188224241435634517098982233237054507837507556598478784373737915227590425) (((1287 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7462fa982b027ff0
  have hBridge9 : q11EdgeS004G007082F01AtanSeries.hi = N3.frac (-611038195974251969418858323383150814036722502838068939194887144588401308610746394051340658001077515554902317334786968076735573979418483939770347751) (((1287 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_438016be9767b1ed
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) + (-611038195981563709739495657400772682928927262532019302049211532078559647176188224241435634517098982233237054507837507556598478784373737915227590425 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (647286721422269099300546623119900174358477481360951275616988901460925195039842372631338088012555366836545248665922603697280540884797105201117541217048682189541139 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G007082F01AtanSeries.lo) = N3.frac (647286721422269099300546623119900174358477481360951275616988901460925195039842372631338088012555366836545248665922603697280540884797105201117541217048682189541139) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) + (-611038195974251969418858323383150814036722502838068939194887144588401308610746394051340658001077515554902317334786968076735573979418483939770347751 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (647286721425755608784221671735665076902192587482455860404509391501035597170953884919549142922960344678263003502778204124618995058060776728085070920568968793829613 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G007082F01AtanSeries.hi) = N3.frac (647286721425755608784221671735665076902192587482455860404509391501035597170953884919549142922960344678263003502778204124618995058060776728085070920568968793829613) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G007082F01AtanShifted.lo = N3.frac (647286721422269099300546623119900174358477481360951275616988901460925195039842372631338088012555366836545248665922603697280540884797105201117541217048682189541139) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ddc9dacbbc6f0367
  have hBridge21 : q11EdgeS004G007082F01AtanShifted.hi = N3.frac (647286721425755608784221671735665076902192587482455860404509391501035597170953884919549142922960344678263003502778204124618995058060776728085070920568968793829613) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_68baeb52d08aafe8
  have hInt22 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (647286721422269099300546623119900174358477481360951275616988901460925195039842372631338088012555366836545248665922603697280540884797105201117541217048682189541139 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (647286721422269099300546623119900174358477481360951275616988901460925195039842372631338088012555366836545248665922603697280540884797105201117541217048682189541139 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G007082F01AtanSeries.lo) = q11EdgeS004G007082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (647286721425755608784221671735665076902192587482455860404509391501035597170953884919549142922960344678263003502778204124618995058060776728085070920568968793829613 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (647286721425755608784221671735665076902192587482455860404509391501035597170953884919549142922960344678263003502778204124618995058060776728085070920568968793829613 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G007082F01AtanSeries.hi) = q11EdgeS004G007082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G007082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_edd793c16505b32f : q11EdgeS004G007082F01AtanPositive.lo = N3.frac (5371326424201812476807679734816925134843464767205389481772666506175788779250759972759304829173746593236772609880928032535326517457670013113466735676966704306704147) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G007082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da3ffeac2166c024 : q11EdgeS004G007082F01AtanPositive.hi = N3.frac (5371326424205298986310512624086379812862625218417492196955592030326968945858436536159871371086815366326020510146644841720459815592426463054523666361909625146323181) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G007082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F01AtanPositive_exact : atanP q11EdgeS004G007082F01AtanMagnitude = q11EdgeS004G007082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G007082F01AtanMagnitude q11EdgeS004G007082F01AtanReduced q11EdgeS004G007082F01AtanShifted q11EdgeS004G007082F01AtanPositive
    q11EdgeS004G007082F01AtanReduced_exact q11EdgeS004G007082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F01AtanMagnitude = N3.frac (805576321441703501341) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (1 : Int) * 137399777870000000000 < (805576321441703501341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 668176543571703501340 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G007082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G007082F01AtanShifted.lo = N3.frac (647286721422269099300546623119900174358477481360951275616988901460925195039842372631338088012555366836545248665922603697280540884797105201117541217048682189541139) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ddc9dacbbc6f0367
  have hBridge24 : q11EdgeS004G007082F01AtanShifted.hi = N3.frac (647286721425755608784221671735665076902192587482455860404509391501035597170953884919549142922960344678263003502778204124618995058060776728085070920568968793829613) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_68baeb52d08aafe8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) - (647286721425755608784221671735665076902192587482455860404509391501035597170953884919549142922960344678263003502778204124618995058060776728085070920568968793829613 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (5371326424201812476807679734816925134843464767205389481772666506175788779250759972759304829173746593236772609880928032535326517457670013113466735676966704306704147 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082F01AtanShifted.hi) = N3.frac (5371326424201812476807679734816925134843464767205389481772666506175788779250759972759304829173746593236772609880928032535326517457670013113466735676966704306704147) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) - (647286721422269099300546623119900174358477481360951275616988901460925195039842372631338088012555366836545248665922603697280540884797105201117541217048682189541139 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (5371326424205298986310512624086379812862625218417492196955592030326968945858436536159871371086815366326020510146644841720459815592426463054523666361909625146323181 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082F01AtanShifted.lo) = N3.frac (5371326424205298986310512624086379812862625218417492196955592030326968945858436536159871371086815366326020510146644841720459815592426463054523666361909625146323181) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G007082F01AtanPositive.lo = N3.frac (5371326424201812476807679734816925134843464767205389481772666506175788779250759972759304829173746593236772609880928032535326517457670013113466735676966704306704147) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_edd793c16505b32f
  have hBridge46 : q11EdgeS004G007082F01AtanPositive.hi = N3.frac (5371326424205298986310512624086379812862625218417492196955592030326968945858436536159871371086815366326020510146644841720459815592426463054523666361909625146323181) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_da3ffeac2166c024
  have hInt47 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (5371326424201812476807679734816925134843464767205389481772666506175788779250759972759304829173746593236772609880928032535326517457670013113466735676966704306704147 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (5371326424201812476807679734816925134843464767205389481772666506175788779250759972759304829173746593236772609880928032535326517457670013113466735676966704306704147 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082F01AtanShifted.hi) = q11EdgeS004G007082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (5371326424205298986310512624086379812862625218417492196955592030326968945858436536159871371086815366326020510146644841720459815592426463054523666361909625146323181 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (5371326424205298986310512624086379812862625218417492196955592030326968945858436536159871371086815366326020510146644841720459815592426463054523666361909625146323181 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082F01AtanShifted.lo) = q11EdgeS004G007082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G007082F01AtanValue_exact : atanI q11EdgeS004G007082F01AtanArgument = q11EdgeS004G007082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G007082F01AtanArgument q11EdgeS004G007082F01AtanMagnitude q11EdgeS004G007082F01AtanPositive q11EdgeS004G007082F01AtanValue
    q11EdgeS004G007082F01AtanMagnitude_exact q11EdgeS004G007082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F01AtanArgument = N3.frac (805576321441703501341) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (0 : Int) * 137399777870000000000 ≤ (805576321441703501341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 805576321441703501341 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G007082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082F01AtanPositive.lo = N3.frac (5371326424201812476807679734816925134843464767205389481772666506175788779250759972759304829173746593236772609880928032535326517457670013113466735676966704306704147) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_edd793c16505b32f
  have hBridge10 : q11EdgeS004G007082F01AtanPositive.hi = N3.frac (5371326424205298986310512624086379812862625218417492196955592030326968945858436536159871371086815366326020510146644841720459815592426463054523666361909625146323181) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_da3ffeac2166c024
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1541362611462 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) ≤ (5371326424201812476807679734816925134843464767205389481772666506175788779250759972759304829173746593236772609880928032535326517457670013113466735676966704306704147 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1548019336142240067022326399605836613766304410416295776983993372625752707022738215372794721377257485888941751437565141368586717779591047635050362418346217619587072 rfl
  have hInt13 : (5371326424201812476807679734816925134843464767205389481772666506175788779250759972759304829173746593236772609880928032535326517457670013113466735676966704306704147 : Int) * 1099511627776 < ((1541362611462 : Int)+1) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2283548794595715028066742618513789465314702411797657118329016849845344693510020834133234364394984265670027040860990541449293478504935799431061637581653782380412927 rfl
  have hBridge14 : (rdn q11EdgeS004G007082F01AtanPositive.lo) = N3.frac (1541362611462) 1099511627776 := root129_rdn_cert (1541362611462 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1541362611464 : Int)-1) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) < (5371326424205298986310512624086379812862625218417492196955592030326968945858436536159871371086815366326020510146644841720459815592426463054523666361909625146323181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1549908944120567535900533886191285563826986190690095542913088848407993508372563585308341422399158679078364753729710230236275397501629311856931868435782922672275455 rfl
  have hInt17 : (5371326424205298986310512624086379812862625218417492196955592030326968945858436536159871371086815366326020510146644841720459815592426463054523666361909625146323181 : Int) * 1099511627776 ≤ (1541362611464 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2281659186617387559188535131928340515254020631523857352399921374063103892160195464197687663373083072480604038568845452581604798782897535209180131564217077327724544 rfl
  have hBridge18 : (rup q11EdgeS004G007082F01AtanPositive.hi) = N3.frac (1541362611464) 1099511627776 := root129_rup_cert (1541362611464 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G007082F01AtanValue.lo = N3.frac (770681305731) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G007082F01AtanValue.hi = N3.frac (192670326433) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1541362611462 : Int) * 549755813888 = (770681305731 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G007082F01AtanPositive.lo) = q11EdgeS004G007082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1541362611464 : Int) * 137438953472 = (192670326433 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G007082F01AtanPositive.hi) = q11EdgeS004G007082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G007082F01 : EV := ⟨⟨((1138672000925 : Rat) / 549755813888), ((35583500029 : Rat) / 17179869184)⟩, ⟨((2905791743783 : Rat) / 2199023255552), ((2905791743785 : Rat) / 2199023255552)⟩, ⟨((770681305731 : Rat) / 549755813888), ((192670326433 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G007082F01AtU_exact : edge q11EdgeS004G007082F01U q11EdgeS004G007082Y = q11EdgeS004G007082F01 := by
  refine q11Edge082_exact q11EdgeS004G007082F01U q11EdgeS004G007082Y q11EdgeS004G007082F01LogArgument q11EdgeS004G007082F01AtanArgument q11EdgeS004G007082F01LogValue q11EdgeS004G007082F01AtanValue q11EdgeS004G007082F01
    q11EdgeS004G007082F01LogArgument_exact q11EdgeS004G007082F01AtanArgument_exact q11EdgeS004G007082F01LogValue_exact q11EdgeS004G007082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F01U = N3.frac (805576321441703501341) (217999941800047045000) := rfl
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
  have hInt18 : (0 : Int) * 217999941800047045000 ≤ (805576321441703501341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 805576321441703501341 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G007082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43599988360009409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43599988360009408 rfl
  have hInt22 : (0 : Int) * 43599988360009409 ≤ (27479955574000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27479955574000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G007082F01LogValue.lo = N3.frac (2905791743783) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G007082F01LogValue.hi = N3.frac (2905791743785) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2905791743783 : Int) * (2199023255552 : Int) = (2905791743783 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F01LogValue.lo) = N3.frac (2905791743783) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2905791743785 : Int) * (2199023255552 : Int) = (2905791743785 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F01LogValue.hi) = N3.frac (2905791743785) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G007082F01AtanValue.lo = N3.frac (770681305731) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G007082F01AtanValue.hi = N3.frac (192670326433) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2905791743783 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (706768488231 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F01LogValue.lo) - (1 : Rat)) = N3.frac (706768488231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (805576321441703501341 : Int) * (706768488231 : Int) * (479386941727285979922657443840000 : Int) = (569355958860042894040118051217771 : Int) * 217999941800047045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F01LogValue.lo) - (1 : Rat))) = N3.frac (569355958860042894040118051217771) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (187260524112221085907288064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27479955574000000 : Int) * (770681305731 : Int) * (187260524112221085907288064 : Int) = (165455375337501496832765625 : Int) * 43599988360009409 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G007082Y * q11EdgeS004G007082F01AtanValue.lo) = N3.frac (165455375337501496832765625) (187260524112221085907288064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (187260524112221085907288064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((569355958860042894040118051217771 : Int) * 187260524112221085907288064 + (165455375337501496832765625 : Int) * 479386941727285979922657443840000) * (479386941727285979922657443840000 : Int) = (992921719724046725931998051217771 : Int) * 479386941727285979922657443840000 * 187260524112221085907288064 := rfl
  have hBridge57 : ((q11EdgeS004G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F01AtanValue.lo)) = N3.frac (992921719724046725931998051217771) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2905791743785 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (706768488233 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F01LogValue.hi) - (1 : Rat)) = N3.frac (706768488233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (805576321441703501341 : Int) * (706768488233 : Int) * (479386941727285979922657443840000 : Int) = (569355958861654046683001458220453 : Int) * 217999941800047045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F01LogValue.hi) - (1 : Rat))) = N3.frac (569355958861654046683001458220453) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (46815131028055271476822016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27479955574000000 : Int) * (192670326433 : Int) * (46815131028055271476822016 : Int) = (41363843834429045996421875 : Int) * 43599988360009409 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G007082Y * q11EdgeS004G007082F01AtanValue.hi) = N3.frac (41363843834429045996421875) (46815131028055271476822016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (46815131028055271476822016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((569355958861654046683001458220453 : Int) * 46815131028055271476822016 + (41363843834429045996421875 : Int) * 479386941727285979922657443840000) * (479386941727285979922657443840000 : Int) = (992921719726207477686361458220453 : Int) * 479386941727285979922657443840000 * 46815131028055271476822016 := rfl
  have hBridge77 : ((q11EdgeS004G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F01AtanValue.hi)) = N3.frac (992921719726207477686361458220453) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (479386941727285979922657443840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2277344001850 : Int) * 479386941727285979922657443840000 ≤ (992921719724046725931998051217771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81656302911071337233980164407296 rfl
  have hInt80 : (992921719724046725931998051217771 : Int) * 1099511627776 < ((2277344001850 : Int)+1) * 479386941727285979922657443840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397730638816214642688677279432703 rfl
  have hBridge81 : (rdn ((q11EdgeS004G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F01AtanValue.lo))) = N3.frac (2277344001850) 1099511627776 := root129_rdn_cert (2277344001850 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (479386941727285979922657443840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2277344001856 : Int)-1) * 479386941727285979922657443840000 < (992921719726207477686361458220453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60493272934598781788775962902527 rfl
  have hInt84 : (992921719726207477686361458220453 : Int) * 1099511627776 ≤ (2277344001856 : Int) * 479386941727285979922657443840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 418893668792687198133881480937472 rfl
  have hBridge85 : (rup ((q11EdgeS004G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F01AtanValue.hi))) = N3.frac (2277344001856) 1099511627776 := root129_rup_cert (2277344001856 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G007082F01.g.lo = N3.frac (1138672000925) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2277344001850 : Int) * 549755813888 = (1138672000925 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F01AtanValue.lo))) = q11EdgeS004G007082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G007082F01.g.hi = N3.frac (35583500029) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2277344001856 : Int) * 17179869184 = (35583500029 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F01AtanValue.hi))) = q11EdgeS004G007082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G007082F01.l.lo = N3.frac (2905791743783) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2905791743783 : Int) * 2199023255552 = (2905791743783 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F01LogValue.lo) = q11EdgeS004G007082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G007082F01.l.hi = N3.frac (2905791743785) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2905791743785 : Int) * 2199023255552 = (2905791743785 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F01LogValue.hi) = q11EdgeS004G007082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G007082F01.a.lo = N3.frac (770681305731) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (770681305731 : Int) * 549755813888 = (770681305731 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G007082F01AtanValue.lo = q11EdgeS004G007082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G007082F01.a.hi = N3.frac (192670326433) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (192670326433 : Int) * 137438953472 = (192670326433 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G007082F01AtanValue.hi = q11EdgeS004G007082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G007082F01_exact : edge (q11EdgeS004G007082X + frequencyEdge 1) q11EdgeS004G007082Y = q11EdgeS004G007082F01 := by
  rw [q11EdgeS004G007082F01U_exact]
  exact q11EdgeS004G007082F01AtU_exact

end Li2Lean.P0.Q11Data
end
